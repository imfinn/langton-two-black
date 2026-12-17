import Langton.K4Normal

/-! # Uniform call bounds from a transverse strip

The two endpoints of a matched paint version have opposite colors on
the same checker axis. One of their four incident steps must touch a
strictly lower level of the oblique coordinate. At a site within one
role, only the first and last calls can have their partner outside.
All other calls can therefore be counted inductively at lower levels.
This proof uses only simultaneous finite samples from replay.
-/
namespace Langton.F63.B92.Replay
open Filter Finset K4
variable {R k D L : ℕ} {A : ℕ → Recording R k D L} {x : Film} (h : Replay A x)

namespace Column

private theorem turn_low {v : Point} (vx : 0 < v.1) (vy : v.2 ≠ 0)
    (u t : Dir) (c : Bool) (e : horizontal t = horizontal u) :
    (0 < normal v (vec u) ∨ normal v (vec (turn c u)) < 0) ∨
    (0 < normal v (vec t) ∨ normal v (vec (turn (!c) t)) < 0) := by
  cases u <;> cases t <;> cases c <;>
    simp [horizontal,turn,left,right,normal_apply,vec] at e ⊢ <;> omega

private def stepWord (b : Bool) := if b then tick⁻¹ else tick

private theorem next_low {v : Point} (w : Word)
    (low : 0 < normal v (vec (hd x w)) ∨
      normal v (vec (turn (x (w,.black)) (hd x w))) < 0) :
    ∃ b : Bool, ∃ d : Dir, h.role (w*stepWord b) = h.role w ∧
      pos x (w*stepWord b) = pos x w + vec d ∧ normal v (vec d) < 0 := by
  rcases low with l|l
  · have posPrev : pos x w = pos x (w*tick⁻¹) + vec (hd x w) := by
      simpa using h.step_eq (w*tick⁻¹)
    have opp : vec (left (left (hd x w))) = -vec (hd x w) := by
      cases hd x w <;> simp [vec,left]
    refine ⟨true,left (left (hd x w)),?_,?_,?_⟩
    · simpa [stepWord] using h.prole w 1
    · rw [opp,posPrev,add_neg_cancel_right]
      rfl
    · rw [opp,map_neg]; omega
  · refine ⟨false,_,?_,?_,l⟩
    · simpa [stepWord] using h.nrole w 1
    · exact (h.step_eq w).trans (by rw [h.next])

private def move (a b : Bool) := (if a then star else 1) * stepWord b

private theorem pair_low {v : Point} (vx : 0 < v.1) (vy : v.2 ≠ 0)
    (w : Word) (same : h.role w = h.role (w*star)) :
    ∃ a b : Bool, ∃ d : Dir, h.role (w*move a b) = h.role w ∧
      pos x (w*move a b) = pos x w + vec d ∧ normal v (vec d) < 0 := by
  have low := turn_low vx vy (hd x w) (hd x (w*star)) (x (w,.black)) (h.mate_axis w)
  rw [← h.mate_color w] at low
  rcases low with l|l
  · obtain ⟨b,d,r,s,q⟩ := next_low h w l
    exact ⟨false,b,d,by simpa [move] using And.intro r (And.intro s q)⟩
  · obtain ⟨b,d,r,s,q⟩ := next_low h (w*star) l
    rw [h.mate_pos] at s
    exact ⟨true,b,d,by simpa [move,mul_assoc] using And.intro (r.trans same.symm) (And.intro s q)⟩

/-- Distinct dates remain distinct after any common word, since the
calendar permutations on every finite recording are bijective. -/
private def Apart (u w : Word) := ∀ᶠ i in atTop, h.time i u ≠ h.time i w

private theorem move_apart {u w : Word} (a : Apart h u w) (g : Word) :
    Apart h (u*g) (w*g) := by
  apply a.mono
  intro i neq eq
  have tie : h.idx i (u*g) = h.idx i (w*g) := Fin.ext eq
  unfold idx at tie
  rw [Recording.move_mul,Recording.move_mul] at tie
  exact neq (congrArg Fin.val (((A (h.n i)).move g).injective tie))

private def external (w : Word) (b : Bool) :=
  if b then h.role w < h.role (w*star) else h.role (w*star) < h.role w

private theorem extremal {u w : Word} (same : h.role u = h.role w)
    (site : pos x u = pos x w) (b : Bool) (e : external h w b) :
    ∀ᶠ i in atTop, if b then h.time i u ≤ h.time i w else h.time i w ≤ h.time i u := by
  have eq : ∀ᶠ i in atTop, (h.state i u).pos = (h.vert i w).site := by
    filter_upwards [h.position u,h.position w,h.at_vertex w] with i p q c
    rw [← c.2,p,q,site]
  cases b
  · change h.role (w*star) < h.role w at e
    filter_upwards [eq,h.at_vertex w,h.incoming w ((h.less _ _).mp e),
      h.before (e.trans_eq same.symm)] with i site' mem endpoints before
    change h.time i w ≤ h.time i u
    by_contra! lt
    exact ((A (h.n i)).sound _ mem.1).unused (h.time i u) (by omega) (by omega) site'
  · change h.role w < h.role (w*star) at e
    filter_upwards [eq,h.at_vertex w,h.outgoing w ((h.less _ _).mp e),
      h.before (same.trans_lt e)] with i site' mem endpoints before
    change h.time i u ≤ h.time i w
    by_contra! lt
    exact ((A (h.n i)).sound _ mem.1).unused (h.time i u) (by omega) (by omega) site'

private theorem external_unique {u w : Word} (same : h.role u = h.role w)
    (site : pos x u = pos x w) (b : Bool) (e : external h w b) (f : external h u b) :
    ¬ Apart h u w := by
  intro a
  obtain ⟨i,ne,l,r⟩ := (a.and ((extremal h same site b e).and
    (extremal h same.symm site.symm b f))).exists
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at l r <;> omega

private abbrev Label := Bool ⊕ Bool × Bool × Dir

private def ValidLabel (v : Point) (w : Word) : Label → Prop
  | .inl b => external h w b
  | .inr (a,b,d) => h.role (w*move a b) = h.role w ∧
      pos x (w*move a b) = pos x w + vec d ∧ normal v (vec d) < 0

private theorem exists_label {v : Point} (vx : 0 < v.1) (vy : v.2 ≠ 0) (w : Word) :
    ∃ l, ValidLabel h v w l := by
  rcases lt_trichotomy (h.role w) (h.role (w*star)) with e|e|e
  · exact ⟨.inl true,e⟩
  · obtain ⟨a,b,d,r,s,q⟩ := pair_low h vx vy w e
    exact ⟨.inr (a,b,d),r,s,q⟩
  · exact ⟨.inl false,e⟩

private def visits : ℕ → ℕ
  | 0 => 0
  | n+1 => (visits n + 1) * Fintype.card Label

/-- Induction on the number of available levels, valid for arbitrary
finite samples. The distinctness requirement is about actual dates, not
the words representing them. -/
private theorem site_bound {v : Point} (vx : 0 < v.1) (vy : v.2 ≠ 0)
    (r : h.Role) (lo : ℤ) (lower : ∀ w, h.role w = r → lo ≤ normal v (pos x w))
    (n : ℕ) (p : Point) (high : normal v p < lo + n) (s : Finset ℤ) (w : ℤ → Word)
    (role : ∀ t ∈ s, h.role (w t) = r) (site : ∀ t ∈ s, pos x (w t) = p)
    (inj : ∀ t ∈ s, ∀ t' ∈ s, t ≠ t' → Apart h (w t) (w t')) :
    s.card ≤ visits n := by
  classical
  induction n generalizing p s w with
  | zero =>
    have emp : s = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro t a
      have b := lower _ (role t a)
      rw [site t a] at b
      omega
    simp [emp]
  | succ n ih =>
    choose f valid using (fun t => exists_label h vx vy (w t))
    rw [visits,← card_univ]
    apply card_le_mul_card_image_of_maps_to (f:=f) (fun _ _ => mem_univ _)
    intro l _
    let t := s.filter (fun i => f i = l)
    have sub (i) (hi : i ∈ t) : i ∈ s := (mem_filter.mp hi).1
    have tag (i) (hi : i ∈ t) : ValidLabel h v (w i) l :=
      (mem_filter.mp hi).2 ▸ valid i
    rcases l with b|⟨a,b,d⟩
    · apply le_trans _ (Nat.le_add_left 1 (visits n))
      apply card_le_one.mpr
      intro i u j z
      have ui := sub i u
      have zj := sub j z
      apply Classical.byContradiction
      intro neq
      exact external_unique h ((role i ui).trans (role j zj).symm)
        ((site i ui).trans (site j zj).symm) b (tag j z) (tag i u) (inj i ui j zj neq)
    · by_cases non : t.Nonempty
      · obtain ⟨i,hi⟩ := non
        have dneg : normal v (vec d) < 0 := (tag i hi).2.2
        apply le_trans _ (Nat.le_succ _)
        apply ih (p + vec d) (by rw [map_add]; omega) t (fun j => w j * move a b)
        · exact fun j u => (tag j u).1.trans (role j (sub j u))
        · exact fun j u => (tag j u).2.1.trans (by rw [site j (sub j u)])
        · exact fun j u k z ne => move_apart h (inj j (sub j u) k (sub k z) ne) _
      · change t.card ≤ _
        simp [not_nonempty_iff_eq_empty.mp non]
end Column

/-- A transverse width bound yields a uniform bound on calls per column
for every role, with no recurrence or asymptotic speed assumption. -/
theorem column_calls_of_width (v : Point) (vx : 0 < v.1) (vy : v.2 ≠ 0) (W : ℕ)
    (width : ∀ u w, h.role u = h.role w →
      (normal v (pos x u) - normal v (pos x w)).natAbs ≤ W) :
    ∃ M : ℕ, ∀ (w : Word) (c : ℤ) (s : Finset ℤ),
      (∀ t ∈ s, (pos x (w*tick^t)).1 = c) → s.card ≤ M := by
  refine ⟨Column.visits (2*W+1) * (2*W+1),?_⟩
  intro w c s col
  let lo := normal v (pos x w) - W
  let f (t : ℤ) := normal v (pos x (w * tick^t))
  have lower (u) (e : h.role u = h.role w) : lo ≤ normal v (pos x u) := by
    have := width u w e
    unfold lo
    omega
  have image (t : ℤ) (_ : t ∈ s) : f t ∈ Icc lo (lo + 2*W) := by
    have := width _ _ (h.zrole w t)
    apply mem_Icc.mpr
    unfold lo f
    omega
  have size : (Icc lo (lo + 2*W)).card = 2*W+1 := by
    rw [Int.card_Icc]
    omega
  rw [← size]
  apply card_le_mul_card_image_of_maps_to image
  intro a ha
  rw [size]
  let t := s.filter (fun i => f i = a)
  by_cases non : t.Nonempty
  · obtain ⟨i,hi⟩ := non
    obtain ⟨ui,eq⟩ := mem_filter.mp hi
    have high : normal v (pos x (w*tick^i)) < lo + ((2*W+1:ℕ):ℤ) := by
      have := (mem_Icc.mp ha).2
      change f i < _
      omega
    apply Column.site_bound h vx vy _ lo lower _ _ high t (fun j => w*tick^j)
    · exact fun j _ => h.zrole w j
    · intro j zj
      obtain ⟨z,e⟩ := mem_filter.mp zj
      exact normal_inj v vx ((col j z).trans (col i ui).symm) (e.trans eq.symm)
    · intro j _ k _ ne
      exact ((h.ztime w j).and (h.ztime w k)).mono (fun _ z => by omega)
  · change t.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp non]

end Langton.F63.B92.Replay
