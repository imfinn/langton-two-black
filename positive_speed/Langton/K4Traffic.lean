import Langton.K4Ticket

/-!
# Uniform traffic away from the extreme handoff bands

For each date, choose a nearby long endpoint, then an external witness.
Record its time offset, local displacement, two signs and the witness site.
The external call is determined by its site, sign and role. Its cut then
determines the original long version by simultaneous occupancy, and the
long endpoint's sign fixes its date. This gives a uniform finite count.
-/

namespace Langton.F63.B92
open Filter Finset
open scoped Classical

namespace Replay

variable {R D L : ℕ} {A : ℕ → Recording R 4 D L} {x : Film} (h : Replay A x)
include h

/-- A common cut, site and endpoint sign suffice to identify a date. -/
theorem same_live_date (u v : Word) (site : pos x u = pos x v)
    (sign : x (u,.black) = x (v,.black)) (cut : ℕ → ℕ)
    (lu : ∀ᶠ i in atTop, Live (h.vert i u) (cut i))
    (lv : ∀ᶠ i in atTop, Live (h.vert i v) (cut i)) :
    ∀ᶠ i in atTop, h.time i u = h.time i v := by
  filter_upwards [lu,lv,h.at_vertex u,h.at_vertex v,h.site_diff u v,h.color_end u,h.color_end v]
    with i liveU liveV a b diff cu cv
  rw [site,sub_self] at diff
  have eq := live_unique ((A (h.n i)).sound _ a.1) ((A (h.n i)).sound _ b.1)
    liveU liveV (sub_eq_zero.mp diff)
  rw [eq,sign] at cu
  cases e : x (v,.black) <;> simp [e] at cu cv <;> omega

/-- Each role has at most one external endpoint of each color per site. -/
theorem external_same_date (u v : Word) (role : h.role u = h.role v)
    (eu : h.role u ≠ h.role (u*star)) (ev : h.role v ≠ h.role (v*star))
    (site : pos x u = pos x v) (sign : x (u,.black) = x (v,.black)) :
    ∀ᶠ i in atTop, h.time i u = h.time i v := by
  obtain ⟨z,e⟩ := (h.same_iff _ _).mp ((h.same _ _).mp role)
  let cut (i) := if x (v,.black) then min (h.time i u) (h.time i v)
                 else max (h.time i u) (h.time i v) + 1
  apply h.same_live_date u v site sign cut
  · filter_upwards [h.color_end u,h.external_long u eu z.natAbs,e] with i c long shift
    rw [sign] at c
    unfold Live cut
    cases b : x (v,.black) <;> simp [b] at c ⊢ <;> omega
  · filter_upwards [h.color_end v,h.external_long v ev z.natAbs,e] with i c long shift
    unfold Live cut
    cases b : x (v,.black) <;> simp [b] at c ⊢ <;> omega

theorem move_box (w : Word) {n q : ℕ} (le : n ≤ q) :
    pos x (w*tick^n) - pos x w ∈ box q := by
  obtain ⟨i,date,p,t⟩ := ((h.ztime w (n:ℤ)).and
    ((h.position (w*tick^n)).and (h.position w))).exists
  rw [zpow_natCast] at date
  have d := sup_run (A (h.n i)).c (h.time i w) (h.time i (w*tick^n)) (by omega)
  unfold state at p t
  rw [p,t] at d
  simp only [sup,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub] at d
  simp only [box,mem_product,mem_Icc,Prod.fst_sub,Prod.snd_sub]
  omega

end Replay

/-- Bound the candidates for the whole neighborhood in one finite set. -/
private theorem nearby_landing (N : Point →+ ℤ) (W R q : ℕ) :
    ∃ C M : ℕ, ∀ (z : Point) (bands : Finset ℤ), bands.card ≤ 2 →
      (∀ b ∈ bands, C < (N z-b).natAbs) →
      ∃ s : Finset Point, s.card ≤ M ∧ ∀ y : Point, y-z ∈ box q →
        y ∈ s ∧ ∀ f : Point, Landing R (clipRadius R) (f-y) →
          (∃ b ∈ bands, (N f-b).natAbs ≤ W) → f ∈ s := by
  obtain ⟨C,M,H⟩ := landing_bound N W R (clipRadius R)
  let cost := (box q).sup (fun p => (N p).natAbs)
  refine ⟨C+cost,(box q).card * (M+1),fun z bands sz deep => ?_⟩
  have shift (p) (hp : p ∈ box q) (b) (hb : b ∈ bands) : C < (N (p+z)-b).natAbs := by
    have := deep b hb
    have bound : (N p).natAbs ≤ cost := Finset.le_sup (f:=fun x => (N x).natAbs) hp
    rw [map_add];omega
  choose! s card pay using fun p (hp : p ∈ box q) => H (p+z) bands sz (shift p hp)
  let u (p : Point) := insert (p+z) (s p)
  have size (p) (hp : p ∈ box q) : (u p).card ≤ M+1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card p hp))
  refine ⟨(box q).biUnion u,card_biUnion_le.trans (sum_le_card_nsmul _ _ _ size),?_⟩
  intro y hy
  constructor
  · exact mem_biUnion.mpr ⟨y-z,hy,mem_insert.mpr (.inl (sub_add_cancel y z).symm)⟩
  intro f land near
  refine mem_biUnion.mpr ⟨y-z,hy,mem_insert.mpr (.inr (pay _ hy _ ?_ near))⟩
  rwa [sub_add_cancel]

/-- Deep per-site traffic, uniformly over films, roles, sample lengths and
band registrations. Only the extreme external calls are required to be near
the supplied bands. Both normal orientation and origin are arbitrary. -/
theorem deep_traffic (N : Point →+ ℤ) (W R : ℕ) :
    ∃ C M : ℕ, ∀ {D L} {A : ℕ → Recording R 4 D L} {x : Film} (h : Replay A x)
      (bands : h.Role → Finset ℤ), (∀ a, (bands a).card ≤ 2) →
      (∀ w, h.role w ≠ h.role (w*star) → ∀ j, x (w,.rank j) = true → (j=0 ∨ j=3) →
        ∃ b ∈ bands (h.role w), (N (pos x w)-b).natAbs ≤ W) →
      ∀ (a : h.Role) (z : Point), (∀ b ∈ bands a, C < (N z-b).natAbs) →
      ∀ O : Finset Word, (∀ w ∈ O, h.role w = a ∧ pos x w = z) →
        (∀ u ∈ O, ∀ v ∈ O, u ≠ v → h.Before u v ∨ h.Before v u) → O.card ≤ M := by
  let q := shortLimit (longLimit R)
  obtain ⟨C,M,H⟩ := nearby_landing N W R q
  refine ⟨C,(q+1)*((box q).card*(2*(M*2))),?_⟩
  intro D L A x h bands sz ext a z deep O atz sep
  obtain ⟨s,card,cover⟩ := H z (bands a) (sz a) deep
  choose n hn lng using fun w => h.nearby_long w (longLimit R)
  let u := fun w => w*tick^(n w)
  choose v role outer mark live using fun w => h.external_witness (u w) (lng w)
  have near (w) (hw : w ∈ O) : pos x (u w)-z ∈ box q := by
    rw [← (atz w hw).2]
    exact h.move_box w (Nat.le_of_lt_succ (mem_range.mp (hn w)))
  have vr (w) (hw : w ∈ O) : h.role (v w) = a :=
    (role w).trans ((h.nrole w _).trans (atz w hw).1)
  have inc (w) (hw : w ∈ O) : pos x (v w) ∈ s := by
    have cov := cover _ (near w hw)
    rcases mark w with eq|⟨land,j,rk,out⟩
    · rw [eq];exact cov.1
    have e := ext _ (outer w) j rk out
    rw [vr w hw] at e
    exact cov.2 _ land e
  let ticket (w : Word) := (n w, pos x (u w)-z, x (u w,.black), pos x (v w), x (v w,.black))
  let T := range (q+1) ×ˢ (box q ×ˢ ((univ : Finset Bool) ×ˢ (s ×ˢ (univ : Finset Bool))))
  have count : T.card ≤ (q+1)*((box q).card*(2*(M*2))) := by
    simp only [T,card_product,card_range,card_univ,Fintype.card_bool]
    gcongr
  refine (card_le_card_of_injOn ticket ?_ ?_).trans count
  · intro w hw
    exact mem_product.mpr ⟨hn w,mem_product.mpr ⟨near w hw,mem_product.mpr
      ⟨mem_univ _,mem_product.mpr ⟨inc w hw,mem_univ _⟩⟩⟩⟩
  intro w hw w' hw' eq
  simp only [ticket,Prod.mk.injEq,sub_left_inj] at eq
  obtain ⟨time,site,sign,f,pol⟩ := eq
  have dates := h.external_same_date (v w) (v w') ((vr w hw).trans (vr w' hw').symm)
    (outer w) (outer w') f pol
  have together := h.same_live_date (u w) (u w') site sign (fun i => h.cutAt i (v w))
    (live w) (by
      filter_upwards [dates,live w'] with i d l
      unfold Replay.cutAt at l ⊢
      rwa [d,pol])
  have eqtime : ∀ᶠ i in atTop, h.time i w = h.time i w' := by
    filter_upwards [together,h.ztime w (n w:ℤ),h.ztime w' (n w':ℤ)] with i e t t'
    rw [zpow_natCast] at t t'
    unfold u at e
    omega
  by_contra ne
  rcases sep w hw w' hw' ne with lt|gt
  · obtain ⟨_,a,b⟩ := (eqtime.and lt).exists
    omega
  · obtain ⟨_,a,b⟩ := (eqtime.and gt).exists
    omega

end Langton.F63.B92
