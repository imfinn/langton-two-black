import Langton.K4Growth
import Langton.K4Rank

/-! # A wide role gives a small-boundary native sample

Choose a center simultaneously far from all forbidden heights of all
roles within the required middle-rank graph distance. Count calendar dates
instead of generator words. The latter can name the same call many times.
The conclusions give the exact input format of `Replay.restrict_two`.
-/

namespace Langton.F63
open Finset Filter
open scoped Classical
noncomputable section
namespace K4

def widthBound (B C b m n : ℕ) :=
  let N := radius m n
  (2*N+1) * (b * (2*(C+B*N+B)+1))

/-- A uniform bound on every finite subsample gives an injection of all
points in the fiber into a finite set. -/
theorem fiber_injection {β : Type*} {P : β → Prop} {m : ℕ}
    (h : ∀ s : Finset β, (∀ i ∈ s, P i) → s.card ≤ m) :
    ∃ f : {i // P i} → Fin m, Function.Injective f := by
  let A := {i | P i}
  have fin : A.Finite := by
    by_contra no
    obtain ⟨s,sub,card⟩ := Set.Infinite.exists_subset_card_eq no (m+1)
    have := h s (fun _ hi => sub hi)
    omega
  letI := fin.fintype
  have small : Fintype.card (↥A) ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin,← Set.toFinset_card]
    exact h A.toFinset fun i hi => (show i ∈ A by simpa using hi)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le small
  exact ⟨f,f.injective⟩

end K4
namespace B92.Replay
open K4

variable {R D L : ℕ} {A : ℕ → Recording R 4 D L} {x : Film}
variable (h : Replay A x)

/-- Choose one calendar origin per role and name all its integer dates. -/
def dateWord (t : h.Role × ℤ) : Word := (h.surj t.1).choose * tick^t.2

theorem dateWord_role (t : h.Role × ℤ) : h.role (h.dateWord t) = t.1 :=
  (h.zrole _ _).trans (h.surj t.1).choose_spec

theorem dateWord_time (t : h.Role × ℤ) :
    ∀ᶠ i in atTop, (h.time i (h.dateWord t) : ℤ) =
      h.time i (h.surj t.1).choose + t.2 := h.ztime _ _

theorem dateWord_cover (w : Word) :
    ∃ t : h.Role × ℤ, t.1 = h.role w ∧ pos x (h.dateWord t) = pos x w ∧
      ∀ᶠ i in atTop, h.time i w = h.time i (h.dateWord t) := by
  let a := h.role w
  obtain ⟨t,dates⟩ := (h.same_iff _ _).mp ((h.same _ _).mp (h.surj a).choose_spec)
  let v := (a,t)
  have same : ∀ᶠ i in atTop, h.time i w = h.time i (h.dateWord v) := by
    filter_upwards [dates,h.dateWord_time v] with i hi he
    dsimp only [v] at he ⊢
    omega
  refine ⟨v,rfl,?_,same⟩
  obtain ⟨i,e,b,c⟩ := (same.and ((h.position w).and (h.position (h.dateWord v)))).exists
  unfold state at b c
  rw [e,c] at b
  exact add_right_cancel b

theorem dateWord_distinct {u v : h.Role × ℤ} (ne : u ≠ v) :
    h.Before (h.dateWord u) (h.dateWord v) ∨ h.Before (h.dateWord v) (h.dateWord u) := by
  rcases lt_trichotomy u.1 v.1 with e|e|e
  · exact .inl (h.before (by rwa [h.dateWord_role,h.dateWord_role]))
  · rcases lt_or_gt_of_ne (show u.2 ≠ v.2 from fun he => ne (Prod.ext e he)) with lt|lt
    · left
      unfold Before
      filter_upwards [h.dateWord_time u,h.dateWord_time v] with i p q
      rw [e] at p
      omega
    · right
      unfold Before
      filter_upwards [h.dateWord_time u,h.dateWord_time v] with i p q
      rw [e] at p
      omega
  · exact .inr (h.before (by rwa [h.dateWord_role,h.dateWord_role]))

theorem dateWord_inj : Function.Injective h.dateWord := by
  intro u v eq
  by_contra ne
  rcases h.dateWord_distinct ne with d|d <;> obtain ⟨i,bad⟩ := d.exists <;>
    rw [eq] at bad <;> exact lt_irrefl _ bad

theorem dateWord_sep (s : Finset (h.Role × ℤ)) :
    ∀ u ∈ s.image h.dateWord, ∀ v ∈ s.image h.dateWord,
      u ≠ v → h.Before u v ∨ h.Before v u := by
  intro a ha b hb ne
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := mem_image.mp hb
  exact h.dateWord_distinct (fun e => ne (congrArg _ e))

theorem middle_sym : ∀ ⦃a b⦄, h.Middle a b → h.Middle b a := by
  intro a b
  rw [Middle,Middle,min_comm a b,max_comm a b]
  exact id

/-- A step with a true middle-rank mate moves by at most one in graph distance. -/
theorem middle_mate {w : Word} {j : ℕ} (rank : x (w,.rank j) = true) (mid : j=1 ∨ j=2) :
    h.role w = h.role (w*star) ∨ h.Middle (h.role w) (h.role (w*star)) := by
  by_cases eq : h.role w = h.role (w*star)
  · exact .inl eq
  right
  have idx : ∃ t : Fin 2, t.val+1 = j := by
    rcases mid with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨t,rfl⟩ := idx
  refine ⟨t,?_⟩
  rcases lt_or_gt_of_ne eq with e|e
  · rw [min_eq_left e.le,max_eq_right e.le]
    exact ⟨e,w,rfl,rfl,rank⟩
  · rw [min_eq_right e.le,max_eq_left e.le]
    exact ⟨e,w*star,rfl,h.double _,h.rank_star _ _ rank⟩

private theorem dateWord_walk (b : h.Role × ℤ) :
    ∃ w : ℕ → h.Role × ℤ, Function.Injective w ∧ ∀ t,
      (w t).1 = b.1 ∧ Near (pos x (h.dateWord (w t))) (pos x (h.dateWord b)) t := by
  let w (t : ℕ) : h.Role × ℤ := (b.1,b.2+t)
  refine ⟨w,?_,fun t => ⟨rfl,?_⟩⟩
  · intro i j he
    have := congrArg Prod.snd he
    dsimp [w] at this
    omega
  · induction t with
    | zero => simp [w,Near]
    | succ k ih =>
      have next : h.dateWord (w (k+1)) = h.dateWord (w k) * tick := by
        simp only [dateWord,w,Nat.cast_add,Nat.cast_one,← add_assoc,zpow_add_one,mul_assoc]
      rw [next]
      have ne : Near (pos x (h.dateWord (w k)*tick)) (pos x (h.dateWord (w k))) 1 :=
        ⟨h.tick_dist _ true,h.tick_dist _ false⟩
      unfold Near at *
      omega

/-- One calendar crosses every intermediate integer height to within
one step. Both signs of the offset from the first endpoint are allowed. -/
theorem crosses_height (q : Point → ℤ) (B : ℕ)
    (lip : ∀ p t r, Near p t r → (q p-q t).natAbs ≤ B*r)
    (u v : Word) (same : h.role u = h.role v) (t : ℤ)
    (lo : q (pos x u) ≤ t) (hi : t ≤ q (pos x v)) :
    ∃ w : Word, h.role w = h.role u ∧ (q (pos x w)-t).natAbs ≤ B := by
  obtain ⟨z,e⟩ := h.role_pos u v same
  rw [e] at hi
  let f (k : ℤ) := q (pos x (u*tick^k))
  have step (k : ℤ) : (f (k+1)-f k).natAbs ≤ B := by
    dsimp only [f]
    rw [zpow_add_one, ← mul_assoc]
    exact (lip _ _ 1 ⟨h.tick_dist _ true,h.tick_dist _ false⟩).trans (by simp)
  have aux (k : ℤ) : t ≤ f k → ∃ a : ℤ, (f a-t).natAbs ≤ B := by
    induction k using Int.induction_on with
    | hz =>
      intro high
      have low : f 0 ≤ t := by simpa [f] using lo
      exact ⟨0,by omega⟩
    | hp i ih =>
      intro high
      by_cases prev : t ≤ f i
      · exact ih prev
      · have := step i
        exact ⟨i+1,by omega⟩
    | hn i ih =>
      intro high
      by_cases prev : t ≤ f (-↑i)
      · exact ih prev
      · have e := step (-↑i-1)
        rw [sub_add_cancel] at e
        exact ⟨-↑i-1,by omega⟩
  obtain ⟨a,ha⟩ := aux z hi
  exact ⟨u*tick^a,h.zrole u a,ha⟩

/-- If a role is too wide then one of its calls is deep for every role
in a middle-rank graph ball, uniformly over the spatial ball. -/
theorem width_or_center (pr : h.Priority) (q : Point → ℤ)
    (bands : h.Role → Finset ℤ) (B C b m n : ℕ)
    (lip : ∀ p t r, Near p t r → (q p-q t).natAbs ≤ B*r)
    (nb : ∀ a, (bands a).card ≤ b) :
    (∀ u v, h.role u = h.role v →
      (q (pos x u)-q (pos x v)).natAbs ≤ widthBound B C b m n) ∨
    (∃ w : Word, ∀ a p, Reach h.Middle (h.role w) (radius m n) a →
      Near p (pos x w) (radius m n) → ∀ z ∈ bands a, C < (q p-z).natAbs) := by
  apply or_iff_not_imp_right.mpr
  intro deny
  push_neg at deny
  let N := radius m n
  let d := C+B*N+B
  have ordered (u v : Word) (same : h.role u = h.role v)
      (le : q (pos x u) ≤ q (pos x v)) :
      q (pos x v)-q (pos x u) ≤ ↑(widthBound B C b m n) := by
    obtain ⟨roles,mem,small⟩ := role_ball h.middle_sym (h.middle_injection pr) (h.role u) N
    let band (z : ℤ) := Icc (z-d) (z+d)
    let bad (a : h.Role) := (bands a).biUnion band
    have bad_count (a : h.Role) : (bad a).card ≤ b * (2*d+1) := by
      apply le_trans _ (Nat.mul_le_mul_right (2*d+1) (nb a))
      apply card_biUnion_le_card_mul
      intro z _
      simp only [band,Int.card_Icc]
      omega
    have count : (roles.biUnion bad).card ≤ widthBound B C b m n :=
      (card_biUnion_le_card_mul roles bad _ fun a _ => bad_count a).trans
        (Nat.mul_le_mul_right _ small)
    have cover : Icc (q (pos x u)) (q (pos x v)) ⊆ roles.biUnion bad := by
      intro t ht
      obtain ⟨lo,hi⟩ := mem_Icc.mp ht
      obtain ⟨w,eq,close⟩ := h.crosses_height q B lip u v same t lo hi
      obtain ⟨a,p,reach,near,z,hz,dist⟩ := deny w
      rw [eq] at reach
      refine mem_biUnion.mpr ⟨a,(mem _).mpr reach,mem_biUnion.mpr ⟨z,hz,mem_Icc.mpr ?_⟩⟩
      have := lip p (pos x w) N near
      dsimp only [d]
      omega
    have := (card_le_card cover).trans count
    rw [Int.card_Icc] at this
    omega
  intro u v same
  rcases le_total (q (pos x u)) (q (pos x v)) with le|le
  · have := ordered u v same le
    omega
  · have := ordered v u same.symm le
    omega

/-- Simultaneous spatial and graph restriction on actual replay calls.
The hypotheses on deep calls are a finite traffic bound for distinct dates
and a uniform time bound for mates outside the two middle ranks. Either
all widths are bounded, or we obtain a finite sample with small shell,
distinct dates and a mate and successor representative for each inner call. -/
theorem width_or_crop (pr : h.Priority) (q : Point → ℤ)
    (bands : h.Role → Finset ℤ) (B C b m n R' : ℕ)
    (lip : ∀ p t r, Near p t r → (q p-q t).natAbs ≤ B*r)
    (nb : ∀ a, (bands a).card ≤ b)
    (traffic : ∀ a p, (∀ z ∈ bands a, C < (q p-z).natAbs) →
      ∀ s : Finset Word, (∀ u ∈ s, h.role u = a ∧ pos x u = p) →
      (∀ u ∈ s, ∀ v ∈ s, u ≠ v → h.Before u v ∨ h.Before v u) → s.card ≤ m)
    (short : ∀ w, (∀ z ∈ bands (h.role w), C < (q (pos x w)-z).natAbs) →
      ∀ j, x (w,.rank j) = true → j = 1 ∨ j = 2 ∨
        (∃ z : ℤ, z.natAbs ≤ R' ∧ ∀ᶠ i in atTop,
          (h.time i (w*star) : ℤ) = h.time i w + z)) :
    (∀ u v, h.role u = h.role v →
      (q (pos x u)-q (pos x v)).natAbs ≤ widthBound B C b m n) ∨
    ∃ O I : Finset Word, I ⊆ O ∧
      (∀ a ∈ O, ∀ b ∈ O, a ≠ b → h.Before a b ∨ h.Before b a) ∧
      (∀ w ∈ I,
        (∃ v ∈ O, ∀ᶠ i in atTop, h.time i (w*star) = h.time i v) ∧
        (∃ v ∈ O, ∀ᶠ i in atTop, h.time i (w*tick) = h.time i v)) ∧
      (∀ w ∈ I, ∀ j, x (w,.rank j) = true → j = 1 ∨ j = 2 ∨
        (∃ z : ℤ, z.natAbs ≤ R' ∧ ∀ᶠ i in atTop,
          (h.time i (w*star) : ℤ) = h.time i w + z)) ∧
      n*(O.card-I.card+1) < O.card := by
  rcases h.width_or_center pr q bands B C b m n lip nb with bound|⟨w₀,deep⟩
  · exact .inl bound
  right
  obtain ⟨c,role_c,site_c,_⟩ := h.dateWord_cover w₀
  let site (i : h.Role × ℤ) := pos x (h.dateWord i)
  have clear : ∀ a p, Reach h.Middle c.1 (radius m n) a →
      Near p (site c) (radius m n) → ∀ z ∈ bands a, C < (q p-z).natAbs := by
    dsimp only [site]
    rw [role_c,site_c]
    exact deep
  have data : Traffic h.Middle Prod.fst site c (radius m n) m := by
    intro a p reach near
    apply fiber_injection
    intro s inside
    rw [← card_image_of_injective s h.dateWord_inj]
    refine traffic a p (clear _ _ reach near) _ ?_ (h.dateWord_sep s)
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact ⟨(h.dateWord_role _).trans (inside i hi).1,(inside i hi).2⟩
  obtain ⟨r,I,O,le,mi,mo,sub,thin⟩ := crop h.middle_sym (h.middle_injection pr)
    m n data (h.dateWord_walk c)
  have ok : ∀ w ∈ I.image h.dateWord, ∀ j, x (w,.rank j) = true → j = 1 ∨ j = 2 ∨
      (∃ z : ℤ, z.natAbs ≤ R' ∧ ∀ᶠ i in atTop, (h.time i (w*star) : ℤ) = h.time i w + z) := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    have within := ((mo i).mp (sub hi)).mono le
    apply short
    rw [h.dateWord_role]
    exact clear _ _ within.1 within.2
  refine ⟨O.image h.dateWord, I.image h.dateWord, image_subset_image sub,
    h.dateWord_sep O,?_,ok,?_⟩
  · intro w hw
    obtain ⟨j,_,rank⟩ := h.rank_exists w
    have link : h.role w = h.role (w*star) ∨ h.Middle (h.role w) (h.role (w*star)) := by
      rcases ok w hw j rank with one|two|⟨z,_,e⟩
      · exact h.middle_mate rank (.inl one)
      · exact h.middle_mate rank (.inr two)
      · exact .inl ((h.same _ _).mpr ((h.same_iff _ _).mpr ⟨z,e⟩))
    have move (v : Word) (edge : h.role w = h.role v ∨ h.Middle (h.role w) (h.role v))
        (near : Near (pos x v) (pos x w) 1) :
        ∃ y ∈ O.image h.dateWord, ∀ᶠ i in atTop, h.time i v = h.time i y := by
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
      obtain ⟨s,role_s,site_s,dates⟩ := h.dateWord_cover v
      refine ⟨h.dateWord s,mem_image_of_mem _ ((mo s).mpr ?_),dates⟩
      apply ((mi t).mp ht).move
      · rw [h.dateWord_role] at edge
        rw [role_s]
        exact edge
      · dsimp only [site]
        rw [site_s]
        exact near
    refine ⟨move _ link ?_,move _ (.inl ?_) ⟨h.tick_dist _ true,h.tick_dist _ false⟩⟩
    · simp [h.mate_pos,Near]
    · simpa using (h.nrole w 1).symm
  · rwa [card_image_of_injective _ h.dateWord_inj,card_image_of_injective _ h.dateWord_inj]

end B92.Replay
end
end Langton.F63
