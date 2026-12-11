import Langton.SeedDiameter
import Langton.TailCertificate

/-! An effective fixed-width test and its relation to diameter-only upper bounds. -/

namespace Langton

private theorem projected_tail_at_phase (π : Point →+ ℤ) (c : State)
    {T P : ℕ} {v : Point} (tail : TranslatesFrom (run c T) P v) (k r : ℕ) :
    π (run c (T+(P*k+r))).pos = π (run c (T+r)).pos + (k : ℤ)*π v := by
  rw [run_add c T (P*k+r), translates_pos_offset tail, run_add c T r,
    map_add, map_nsmul, nsmul_eq_mul]

/-- Once the drift in the strip coordinate is zero, one period and the transient suffice. -/
theorem projection_bound_of_translating_period (π : Point →+ ℤ) (c : State)
    {T P : ℕ} {v : Point} (tail : TranslatesFrom (run c T) P v) (flat : π v = 0) (s : ℤ) (w : ℕ)
    (prefixFits : ∀ t ≤ T+P, (π (run c t).pos - s).natAbs ≤ w) :
    ∀ t, (π (run c t).pos - s).natAbs ≤ w := by
  intro t
  by_cases before : t < T
  · exact prefixFits t (by omega)
  · let k := (t-T)/P
    let r := (t-T)%P
    have phase : r < P := Nat.mod_lt _ tail.1
    have eq : T+(P*k+r) = t := by
      dsimp only [k, r]
      rw [Nat.div_add_mod]
      omega
    have level : π (run c t).pos = π (run c (T+r)).pos := by
      rw [← eq, projected_tail_at_phase π c tail, flat, mul_zero, add_zero]
    rw [level]
    exact prefixFits (T+r) (by omega)

/-- A strip containing `2*w+1` period displacements must be parallel to the drift. -/
theorem projection_zero_of_bounded_prefix (π : Point →+ ℤ) (c : State)
    {T P : ℕ} {v : Point} (tail : TranslatesFrom (run c T) P v) (s : ℤ) (w : ℕ)
    (prefixFits : ∀ t ≤ T+P*(2*w+1), (π (run c t).pos - s).natAbs ≤ w) :
    π v = 0 := by
  let n := 2*w+1
  have span : ((n : ℤ)*π v).natAbs ≤ 2*w := by
    have first := (natAbs_le_iff_bounds _ _).mp (prefixFits T (by omega))
    have last := (natAbs_le_iff_bounds _ _).mp (prefixFits (T+P*n) le_rfl)
    have eq : π (run c (T+P*n)).pos = π (run c T).pos + (n : ℤ)*π v := by
      simpa only [Nat.add_zero] using projected_tail_at_phase π c tail n 0
    rw [eq] at last
    exact (natAbs_le_iff_bounds _ _).mpr ⟨by omega, by omega⟩
  by_cases drift : π v = 0
  · exact drift
  · exfalso
    have nz : (π v).natAbs ≠ 0 := by
      intro zero
      exact drift (Int.natAbs_eq_zero.mp zero)
    rw [Int.natAbs_mul, Int.natAbs_ofNat] at span
    have atLeast := Nat.mul_le_mul_left n (Nat.pos_of_ne_zero nz)
    rw [Nat.mul_one] at atLeast
    have le := atLeast.trans span
    dsimp only [n] at le
    omega

private theorem projection_bound_of_translating_prefix (π : Point →+ ℤ) (c : State)
    {T P : ℕ} {v : Point} (tail : TranslatesFrom (run c T) P v) (s : ℤ) (w : ℕ)
    (prefixFits : ∀ t ≤ T+P*(2*w+1), (π (run c t).pos - s).natAbs ≤ w) :
    ∀ t, (π (run c t).pos - s).natAbs ≤ w := by
  apply projection_bound_of_translating_period π c tail
    (projection_zero_of_bounded_prefix π c tail s w prefixFits) s w
  intro t ht
  have onePeriod : P ≤ P*(2*w+1) := Nat.le_mul_of_pos_right P (by omega)
  exact prefixFits t (by omega)

/-- With a translating tail certified, one finite prefix decides the full width.
The extra periods rule out any projection with nonzero drift. -/
theorem fitsDiagonalStrip_iff_check_of_translates (c : State) {T P : ℕ} {v : Point}
    (tail : TranslatesFrom (run c T) P v) (w : ℕ) :
    FitsDiagonalStrip c w ↔ checkStripPrefix c w (T+P*(2*w+1)) = true := by
  rw [checkStripPrefix_eq_true_iff]
  constructor
  · rintro (⟨s, fits⟩ | ⟨s, fits⟩)
    · exact Or.inl ⟨s, fun t _ => fits t⟩
    · exact Or.inr ⟨s, fun t _ => fits t⟩
  · rintro (⟨s, fits⟩ | ⟨s, fits⟩)
    · exact Or.inl ⟨s, projection_bound_of_translating_prefix diagonalHom c tail s w fits⟩
    · exact Or.inr ⟨s, projection_bound_of_translating_prefix
        (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ) c tail s w fits⟩

private def seedLabelCeiling (a : Dir) (l : SeedLabel) : ℤ :=
  let bound : ℕ := l.2.2.sup fun p => (project a p).natAbs
  max (project a l.1) (bound : ℤ)

private theorem seedLabelCeiling_admissible (l : SeedLabel) (a : Dir) :
    Admissible a (seedOfLabel l) (seedLabelCeiling a l) := by
  refine ⟨le_max_left _ _, ?_⟩
  intro p black
  have mem : p ∈ l.2.2 := of_decide_eq_true black
  have sup := Finset.le_sup (f := fun q => (project a q).natAbs) mem
  exact Int.le_natAbs.trans ((Int.ofNat_le.mpr sup).trans (le_max_right _ _))

private def checkLabelStripCertificate (l : SeedLabel) (w n : ℕ) : Bool :=
  let c := seedOfLabel l
  decide (∃ a : Dir, ∃ t P k : Fin (n+1),
    checkDiagonalTail c a (seedLabelCeiling a l) t.val P.val k.val = true ∧
    checkStripPrefix c w (t.val+1+P.val*(2*w+1)) = true)

private theorem checkLabelStripCertificate_sound {l : SeedLabel} {w n : ℕ}
    (ok : checkLabelStripCertificate l w n = true) : FitsDiagonalStrip (seedOfLabel l) w := by
  obtain ⟨a, t, P, k, certificate, prefixFits⟩ := of_decide_eq_true ok
  have tail := (checkDiagonalTail_sound (seedLabelCeiling_admissible l a) certificate).1
  exact (fitsDiagonalStrip_iff_check_of_translates _ tail w).mpr prefixFits

private theorem checkLabelStripCertificate_complete {l : SeedLabel} {w : ℕ}
    (fits : FitsDiagonalStrip (seedOfLabel l) w) : ∃ n, checkLabelStripCertificate l w n = true := by
  let c := seedOfLabel l
  obtain ⟨T, P, v, tail, diag⟩ :=
    (exists_diagonal_strip_iff_diagonal_translation c (seedOfLabel_finite l)).mp ⟨w, fits⟩
  obtain ⟨a, t, k, ok⟩ := checkDiagonalTail_complete c (fun a => seedLabelCeiling a l)
    (seedLabelCeiling_admissible l) tail diag
  let n := t+P+k
  refine ⟨n, decide_eq_true ⟨a, ⟨t, by dsimp [n]; omega⟩, ⟨P, by dsimp [n]; omega⟩,
    ⟨k, by dsimp [n]; omega⟩, ok, ?_⟩⟩
  exact (checkStripPrefix_iff c w).mpr fits _

private def stopWidthSearch (l : SeedLabel) (w n : ℕ) : Bool :=
  !(checkStripPrefix (seedOfLabel l) w n) || checkLabelStripCertificate l w n

private theorem stopWidthSearch_total (l : SeedLabel) (w : ℕ) : ∃ n, stopWidthSearch l w n = true := by
  by_cases fits : FitsDiagonalStrip (seedOfLabel l) w
  · obtain ⟨n, accept⟩ := checkLabelStripCertificate_complete fits
    exact ⟨n, by simp [stopWidthSearch, accept]⟩
  · obtain ⟨n, reject⟩ : ∃ n, ¬ checkStripPrefix (seedOfLabel l) w n = true :=
      not_forall.mp (fun checks => fits ((checkStripPrefix_iff _ _).mp checks))
    exact ⟨n, by simp [stopWidthSearch, Bool.eq_false_of_not_eq_true reject]⟩

/-- A terminating executable test of a specified half-width for a finite seed. -/
def decideStripWidth (l : SeedLabel) (w : ℕ) : Bool :=
  checkStripPrefix (seedOfLabel l) w (Nat.find (stopWidthSearch_total l w))

theorem decideStripWidth_spec (l : SeedLabel) (w : ℕ) :
    decideStripWidth l w = true ↔ FitsDiagonalStrip (seedOfLabel l) w := by
  constructor
  · intro yes
    have stopped := Nat.find_spec (stopWidthSearch_total l w)
    unfold decideStripWidth at yes
    apply checkLabelStripCertificate_sound
    simpa only [stopWidthSearch, yes, Bool.not_true, Bool.false_or] using stopped
  · intro fits
    exact (checkStripPrefix_iff _ _).mpr fits _

/-- The Chebyshev diameter of a seed stored as finite data. -/
def labelDiameter (l : SeedLabel) : ℕ :=
  let sites := insert l.1 l.2.2
  (sites ×ˢ sites).sup fun pq => gridDistance pq.1 pq.2

private theorem seedOfLabel_diameter_le_labelDiameter (l : SeedLabel) :
    SeedDiameterLE (seedOfLabel l) (labelDiameter l) := by
  have mem (p : Point) (hp : p ∈ seedSites (seedOfLabel l)) : p ∈ insert l.1 l.2.2 := by
    rcases Set.mem_insert_iff.mp hp with rfl | black
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (of_decide_eq_true black)
  intro p hp q hq
  have pair : (p, q) ∈ (insert l.1 l.2.2) ×ˢ (insert l.1 l.2.2) :=
    Finset.mem_product.mpr ⟨mem p hp, mem q hq⟩
  exact Finset.le_sup (f := fun pq => gridDistance pq.1 pq.2) pair

/-- If `F` bounds the envelope, this executable test decides whether any width works. -/
def confinementTestFromBound (F : ℕ → ℕ) (l : SeedLabel) : Bool :=
  decideStripWidth l (F (labelDiameter l))

theorem confinementTestFromBound_spec (F : ℕ → ℕ) (upper : ∀ D, diameterWidthBound D ≤ F D)
    (l : SeedLabel) : confinementTestFromBound F l = true ↔ ∃ w, FitsDiagonalStrip (seedOfLabel l) w := by
  unfold confinementTestFromBound
  rw [decideStripWidth_spec]
  exact ⟨Exists.intro _, fun fits => fitsDiagonalStrip_mono (upper _)
    (fits_at_diameterWidthBound_of_confined _ (seedOfLabel_finite l) (labelDiameter l)
      (seedOfLabel_diameter_le_labelDiameter l) fits)⟩

private theorem exists_true_width (test : SeedLabel → Bool)
    (spec : ∀ l, test l = true ↔ ∃ w, FitsDiagonalStrip (seedOfLabel l) w) (l : SeedLabel)
    (accept : test l = true) : ∃ w, decideStripWidth l w = true := by
  obtain ⟨w, fits⟩ := (spec l).mp accept
  exact ⟨w, (decideStripWidth_spec l w).mpr fits⟩

private def widthFromConfinementTest (test : SeedLabel → Bool)
    (spec : ∀ l, test l = true ↔ ∃ w, FitsDiagonalStrip (seedOfLabel l) w) (l : SeedLabel) : ℕ :=
  if accept : test l = true then Nat.find (exists_true_width test spec l accept) else 0

/-- Given an executable test of confinement, search for the least width of each accepted seed. -/
def diameterWidthFromConfinementTest (test : SeedLabel → Bool)
    (spec : ∀ l, test l = true ↔ ∃ w, FitsDiagonalStrip (seedOfLabel l) w) (D : ℕ) : ℕ :=
  (seedLabels D).sup (widthFromConfinementTest test spec)

theorem diameterWidthFromConfinementTest_eq (test : SeedLabel → Bool)
    (spec : ∀ l, test l = true ↔ ∃ w, FitsDiagonalStrip (seedOfLabel l) w) (D : ℕ) :
    diameterWidthFromConfinementTest test spec D = diameterWidthBound D := by
  apply le_antisymm
  · apply Finset.sup_le
    intro l hl
    unfold widthFromConfinementTest
    split_ifs with accept
    · have fits := (diameterWidthBound_le_iff_labels D (diameterWidthBound D)).mp le_rfl
        l hl ((spec l).mp accept)
      exact Nat.find_min' _ ((decideStripWidth_spec _ _).mpr fits)
    · exact Nat.zero_le _
  · apply (diameterWidthBound_le_iff_labels D _).mpr
    intro l hl fits
    have accept := (spec l).mpr fits
    have bound := Finset.le_sup (f := widthFromConfinementTest test spec) hl
    rw [widthFromConfinementTest, dif_pos accept] at bound
    exact fitsDiagonalStrip_mono bound
      ((decideStripWidth_spec _ _).mp (Nat.find_spec (exists_true_width test spec l accept)))

end Langton
