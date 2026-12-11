import Langton.EscapeClock

namespace Langton

/-- Fractional savings at arbitrarily large first passages for strips
of one half-width, with coordinate x+y and possibly different centers. -/
def DiagonalStripSaving (c : State) : Prop :=
  ∃ w : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ r₀ : ℕ, ∃ r ≥ r₀, ∃ center : ℤ,
    (diagonalExcursionCost c center w (firstRadiusTime c r) : ℝ) ≤
      (1-δ) * (firstRadiusTime c r : ℝ)

theorem diagonalStripSaving_iff_integer (c : State) :
    DiagonalStripSaving c ↔
      ∃ w m : ℕ, 0 < m ∧ ∀ r₀ : ℕ, ∃ r ≥ r₀, ∃ center : ℤ,
        m * diagonalExcursionCost c center w (firstRadiusTime c r) + firstRadiusTime c r ≤
          m * firstRadiusTime c r := by
  constructor
  · rintro ⟨w, δ, hd, claim⟩
    obtain ⟨m, hm⟩ := exists_nat_ge (1 / δ)
    have hscale : 1 ≤ (m : ℝ)*δ := (div_le_iff₀ hd).mp hm
    have hp : 0 < m := by
      have h : (0 : ℝ) < m := (show 0 < 1/δ by positivity).trans_le hm
      exact_mod_cast h
    refine ⟨w, m, hp, ?_⟩
    intro r₀
    obtain ⟨r, hr, center, hs⟩ := claim r₀
    refine ⟨r, hr, center, ?_⟩
    have tnonneg : (0 : ℝ) ≤ (firstRadiusTime c r : ℝ) := by positivity
    have htime := mul_le_mul_of_nonneg_right hscale tnonneg
    have hcost := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))
    have h : (m : ℝ) * (diagonalExcursionCost c center w (firstRadiusTime c r) : ℝ) +
        (firstRadiusTime c r : ℝ) ≤ (m : ℝ) * (firstRadiusTime c r : ℝ) := by
      nlinarith only [htime, hcost]
    exact_mod_cast h
  · rintro ⟨w, m, hm, claim⟩
    have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    refine ⟨w, 1/(m:ℝ), by positivity, ?_⟩
    intro r₀
    obtain ⟨r, hr, center, hs⟩ := claim r₀
    refine ⟨r, hr, center, le_of_mul_le_mul_left ?_ hmr⟩
    have hEq (x : ℝ) : (m : ℝ) * ((1-1/(m:ℝ))*x) = (m : ℝ)*x - x := by
      field_simp [hmr.ne']
      ring
    rw [hEq]
    have h : (m : ℝ) * (diagonalExcursionCost c center w (firstRadiusTime c r) : ℝ) +
        (firstRadiusTime c r : ℝ) ≤ (m : ℝ) * (firstRadiusTime c r : ℝ) := by
      exact_mod_cast hs
    linarith only [h]

theorem translates_pos_offset {c : State} {P : ℕ} {D : Point}
    (h : TranslatesFrom c P D) (q r : ℕ) :
    (run c (P*q+r)).pos = (run c r).pos + q • D := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, show P*q+P+r = P+(P*q+r) by omega, (h.2.2 _).1, ih, succ_nsmul]
    abel

/-- The additive map associated with the coordinate x+y. -/
def diagonalHom : Point →+ ℤ :=
  AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ

theorem diagonal_add_nsmul (p D : Point) (k : ℕ) :
    diagonal (p + k • D) = diagonal p + (k : ℤ)*diagonal D := by
  change diagonalHom (p + k • D) = diagonalHom p + (k : ℤ)*diagonalHom D
  rw [map_add, map_nsmul, nsmul_eq_mul]

private theorem diagonal_at_phase {c : State} {T P : ℕ} {D : Point}
    (h : TranslatesFrom (run c T) P D) {t : ℕ} (ht : T ≤ t) :
    diagonal (run c t).pos = diagonal (run (run c T) ((t-T)%P)).pos +
      (((t-T)/P : ℕ) : ℤ)*diagonal D := by
  have eq : T+(P*((t-T)/P)+(t-T)%P) = t := by
    rw [Nat.div_add_mod]
    omega
  nth_rw 1 [← eq]
  rw [run_add, translates_pos_offset h, diagonal_add_nsmul]

private def stripTimes (c : State) (center : ℤ) (w n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun t => (diagonal (run c t).pos - center).natAbs ≤ w

private theorem time_le_cost_add_stripTimes (c : State) (center : ℤ) (w n : ℕ) :
    n ≤ diagonalExcursionCost c center w n + (stripTimes c center w n).card := by
  induction n with
  | zero => simp [diagonalExcursionCost]
  | succ n ih =>
    have insertTime : stripTimes c center w (n+1) =
        if (diagonal (run c n).pos - center).natAbs ≤ w
          then insert n (stripTimes c center w n) else stripTimes c center w n := by
      unfold stripTimes
      rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hin : (diagonal (run c n).pos - center).natAbs ≤ w
    · have hn : n ∉ stripTimes c center w n := fun hp =>
        Finset.not_mem_range_self (Finset.mem_filter.mp hp).1
      rw [insertTime, if_pos hin, Finset.card_insert_of_not_mem hn]
      simp only [diagonalExcursionCost, if_pos hin, Nat.add_zero]
      omega
    · rw [insertTime, if_neg hin]
      simp only [diagonalExcursionCost, if_neg hin]
      omega

private theorem stripTimes_card_le_of_crossing {c : State} {T P : ℕ} {D : Point}
    (h : TranslatesFrom (run c T) P D) (crossing : diagonal D ≠ 0)
    (center : ℤ) (w n : ℕ) : (stripTimes c center w n).card ≤ T+P*(2*w+1) := by
  let times := stripTimes c center w n
  let tail := times.filter fun t => ¬ t < T
  let code (t : ℕ) :=
    ((t-T)%P, (diagonal (run c t).pos - center + (w : ℤ)).toNat)
  have bounds (t : ℕ) (ht : t ∈ times) :
      0 ≤ diagonal (run c t).pos - center + (w : ℤ) ∧
        diagonal (run c t).pos - center + (w : ℤ) ≤ 2*(w : ℤ) := by
    obtain ⟨lo, hi⟩ := (natAbs_le_iff_bounds _ _).1 (Finset.mem_filter.mp ht).2
    omega
  have tailCount : tail.card ≤ P*(2*w+1) := by
    suffices hc : tail.card ≤ (Finset.range P ×ˢ Finset.range (2*w+1)).card by simpa using hc
    refine Finset.card_le_card_of_injOn code ?_ ?_
    · intro i hi
      obtain ⟨lo, high⟩ := bounds i (Finset.mem_filter.mp hi).1
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ h.1),
        Finset.mem_range.mpr (by dsimp only [code]; omega)⟩
    · intro i hi j hj same
      obtain ⟨hiv, hiT⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjv, hjT⟩ := Finset.mem_filter.mp hj
      have hor : (i-T)%P = (j-T)%P := congrArg Prod.fst same
      have hlevel := congrArg Prod.snd same
      dsimp only [code] at hlevel
      have hlo := (bounds i hiv).1
      have hjlo := (bounds j hjv).1
      have heq : diagonal (run c i).pos = diagonal (run c j).pos := by omega
      rw [diagonal_at_phase h (Nat.le_of_not_gt hiT),
        diagonal_at_phase h (Nat.le_of_not_gt hjT), hor] at heq
      have hmul : (((i-T)/P : ℕ) : ℤ)*diagonal D = (((j-T)/P : ℕ) : ℤ)*diagonal D :=
        add_left_cancel heq
      have hq : (i-T)/P = (j-T)/P := by exact_mod_cast mul_right_cancel₀ crossing hmul
      have hi' := Nat.div_add_mod (i-T) P
      rw [hq, hor, Nat.div_add_mod] at hi'
      omega
  have earlyCount : (times.filter (fun t => t < T)).card ≤ T := by
    simpa using (Finset.card_le_card (show times.filter (fun t => t < T) ⊆ Finset.range T
      from fun t ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2))
  have partition := Finset.filter_card_add_filter_neg_card_eq_card (s := times) (fun t => t < T)
  change (times.filter (fun t => t < T)).card + tail.card = times.card at partition
  change times.card ≤ _
  omega

/-- For any center, a translating tail with nonzero transverse drift
saves at most T + P*(2*w+1) updates against the full excursion charge. -/
theorem time_le_excursion_cost_add_of_crossing {c : State} {T P : ℕ} {D : Point}
    (h : TranslatesFrom (run c T) P D) (crossing : diagonal D ≠ 0)
    (center : ℤ) (w n : ℕ) :
    n ≤ diagonalExcursionCost c center w n + (T+P*(2*w+1)) :=
  (time_le_cost_add_stripTimes c center w n).trans
    (Nat.add_le_add_left (stripTimes_card_le_of_crossing h crossing center w n) _)

theorem no_diagonalStripSaving_of_crossing {c : State} {T P : ℕ} {D : Point}
    (h : TranslatesFrom (run c T) P D) (crossing : diagonal D ≠ 0) :
    ¬ DiagonalStripSaving c := by
  intro claim
  obtain ⟨w, m, _, saving⟩ := (diagonalStripSaving_iff_integer c).mp claim
  let B := T+P*(2*w+1)
  obtain ⟨r, hr, center, hs⟩ := saving (m*B+1)
  let t := firstRadiusTime c r
  have ht : r ≤ t := (firstRadiusTime_reaches c r).trans (escapeRadius_le_time c t)
  have slow : t ≤ diagonalExcursionCost c center w t + B :=
    time_le_excursion_cost_add_of_crossing h crossing center w t
  have scaled := Nat.mul_le_mul_left m slow
  rw [Nat.mul_add] at scaled
  change m * diagonalExcursionCost c center w t + t ≤ m*t at hs
  omega

private theorem eventual_strip_of_parallel {c : State} {T P : ℕ} {D : Point}
    (h : TranslatesFrom (run c T) P D) (parallel : diagonal D = 0) :
    ∃ w : ℕ, ∀ t ≥ T, (diagonal (run c t).pos).natAbs ≤ w := by
  let level (i : ℕ) := (diagonal (run (run c T) i).pos).natAbs
  refine ⟨(Finset.range P).sup level, ?_⟩
  intro t ht
  rw [diagonal_at_phase h ht, parallel, mul_zero, add_zero]
  exact Finset.le_sup (f := level) (Finset.mem_range.mpr (Nat.mod_lt (t-T) h.1))

/-- On a fixed strip tail the saving 1/2 holds at every sufficiently large
radius with that same center. -/
theorem diagonalSaving_half_of_eventually_in_strip (c : State) (center : ℤ) (w T : ℕ)
    (inside : ∀ t ≥ T, (diagonal (run c t).pos - center).natAbs ≤ w) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀,
      (diagonalExcursionCost c center w (firstRadiusTime c r) : ℝ) ≤
        (1/2 : ℝ) * (firstRadiusTime c r : ℝ) := by
  let E := diagonalExcursionCost c center w T
  refine ⟨2*E, ?_⟩
  intro r hr
  let t := firstRadiusTime c r
  have budget : diagonalExcursionCost c center w t ≤ E :=
    diagonalExcursionCost_le_prefix_of_eventually_in_strip c center w T inside t
  have ht : r ≤ t := (firstRadiusTime_reaches c r).trans (escapeRadius_le_time c t)
  have hcount : 2*diagonalExcursionCost c center w t ≤ t := by omega
  have h : 2*(diagonalExcursionCost c center w t : ℝ) ≤ (t : ℝ) := by exact_mod_cast hcount
  linarith only [h]

/-- On a finite seed the saving condition means eventual translation
parallel to x+y = constant. -/
theorem diagonalStripSaving_iff_parallel_translation (c : State) (hfin : FiniteInk c) :
    DiagonalStripSaving c ↔
      ∃ T P : ℕ, ∃ D : Point, TranslatesFrom (run c T) P D ∧ diagonal D = 0 := by
  constructor
  · intro claim
    obtain ⟨w, m, _, saving⟩ := (diagonalStripSaving_iff_integer c).mp claim
    have lin := linear_radius_times_of_diagonal_excursion_saving c w m saving
    obtain ⟨T, P, D, h⟩ := (eventuallyTranslating_iff_linear_radius_times c hfin).mpr lin
    exact ⟨T, P, D, h, by
      by_contra crossing
      exact no_diagonalStripSaving_of_crossing h crossing claim⟩
  · rintro ⟨T, P, D, h, hdir⟩
    obtain ⟨w, inside⟩ := eventual_strip_of_parallel h hdir
    obtain ⟨r₁, good⟩ := diagonalSaving_half_of_eventually_in_strip c 0 w T
      (by simpa only [sub_zero] using inside)
    refine ⟨w, 1/2, by norm_num, ?_⟩
    intro r₀
    refine ⟨max r₀ r₁, le_max_left _ _, 0, ?_⟩
    have eq : (1-1/2 : ℝ) = 1/2 := by norm_num
    rw [eq]
    exact good _ (le_max_right _ _)

/-- Allowing the center to vary gives exactly the same property as having
one strip that contains the whole orbit. The fixed strip can be wider. -/
theorem diagonalStripSaving_iff_bounded_diagonal (c : State) (hfin : FiniteInk c) :
    DiagonalStripSaving c ↔ ∃ w : ℕ, ∀ t, (diagonal (run c t).pos).natAbs ≤ w := by
  constructor
  · intro saving
    obtain ⟨T, P, D, trace, hdir⟩ :=
      (diagonalStripSaving_iff_parallel_translation c hfin).mp saving
    obtain ⟨w, tail⟩ := eventual_strip_of_parallel trace hdir
    let depth (t : ℕ) := (diagonal (run c t).pos).natAbs
    let transient := (Finset.range T).sup depth
    refine ⟨max w transient, ?_⟩
    intro t
    by_cases ht : T ≤ t
    · exact (tail t ht).trans (le_max_left _ _)
    · have h : depth t ≤ transient :=
        Finset.le_sup (f := depth) (Finset.mem_range.mpr (Nat.lt_of_not_ge ht))
      exact h.trans (le_max_right _ _)
  · rintro ⟨w, inside⟩
    have bounds (t : ℕ) (ht : 0 ≤ t) : (diagonal (run c t).pos - 0).natAbs ≤ w := by
      simpa only [sub_zero] using inside t
    have zeroCost (t : ℕ) : diagonalExcursionCost c 0 w t = 0 :=
      Nat.le_zero.mp (diagonalExcursionCost_le_prefix_of_eventually_in_strip c 0 w 0 bounds t)
    refine ⟨w, 1, zero_lt_one, fun r₀ => ⟨r₀, le_rfl, 0, ?_⟩⟩
    simp only [zeroCost, Nat.cast_zero, sub_self, zero_mul, le_rfl]

/-- A proper quarter turn preserves the turn rule and exchanges the two
strip directions. -/
def quarterTurn : Point ≃+ Point where
  toFun p := (-p.2, p.1)
  invFun p := (p.2, -p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [neg_add, add_comm]

def rotateQuarter (c : State) : State :=
  ⟨fun p => c.board (quarterTurn.symm p), quarterTurn c.pos, left c.dir⟩

theorem finiteInk_rotateQuarter {c : State} (h : FiniteInk c) : FiniteInk (rotateQuarter c) := by
  apply (h.image quarterTurn).subset
  intro p hp
  exact ⟨quarterTurn.symm p, hp, quarterTurn.apply_symm_apply p⟩

private theorem quarterTurn_vec (d : Dir) : quarterTurn (vec d) = vec (left d) := by
  cases d <;> rfl

private theorem quarterTurn_step (c : State) : rotateQuarter (step c) = step (rotateQuarter c) := by
  let d := turn (c.board c.pos) c.dir
  have sameColor : (rotateQuarter c).board (rotateQuarter c).pos = c.board c.pos := by
    simp [rotateQuarter]
  have heading : turn ((rotateQuarter c).board (rotateQuarter c).pos) (rotateQuarter c).dir =
      left d := by
    rw [sameColor]
    change turn (c.board c.pos) (left c.dir) = left (turn (c.board c.pos) c.dir)
    cases c.board c.pos <;> cases c.dir <;> rfl
  change State.mk (fun z => (step c).board (quarterTurn.symm z))
      (quarterTurn (c.pos + vec d)) (left d) =
    State.mk (fun z => if z = (rotateQuarter c).pos then !((rotateQuarter c).board z)
      else (rotateQuarter c).board z)
      ((rotateQuarter c).pos + vec (turn ((rotateQuarter c).board (rotateQuarter c).pos)
        (rotateQuarter c).dir))
      (turn ((rotateQuarter c).board (rotateQuarter c).pos) (rotateQuarter c).dir)
  rw [heading, map_add, quarterTurn_vec]
  congr 1
  funext z
  have eq : quarterTurn.symm z = c.pos ↔ z = quarterTurn c.pos := by
    constructor
    · intro h
      simpa only [AddEquiv.apply_symm_apply] using congrArg quarterTurn h
    · intro h
      rw [h, AddEquiv.symm_apply_apply]
  simp only [step, rotateQuarter, eq]

theorem run_rotateQuarter (c : State) (n : ℕ) :
    run (rotateQuarter c) n = rotateQuarter (run c n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih, ← quarterTurn_step, run]

theorem escapeRadius_rotateQuarter (c : State) (n : ℕ) :
    escapeRadius (rotateQuarter c) n = escapeRadius c n := by
  have rel : relPos (rotateQuarter c) n = quarterTurn (relPos c n) := by
    simp only [relPos, run_rotateQuarter, map_sub]
    simp only [rotateQuarter]
  rw [escapeRadius, escapeRadius, rel]
  change max (-(relPos c n).2).natAbs (relPos c n).1.natAbs =
    max (relPos c n).1.natAbs (relPos c n).2.natAbs
  rw [Int.natAbs_neg, max_comm]

theorem firstRadiusTime_rotateQuarter (c : State) (r : ℕ) :
    firstRadiusTime (rotateQuarter c) r = firstRadiusTime c r := by
  apply le_antisymm
  · apply firstRadiusTime_le
    rw [escapeRadius_rotateQuarter]
    exact firstRadiusTime_reaches c r
  · apply firstRadiusTime_le
    simpa only [escapeRadius_rotateQuarter] using firstRadiusTime_reaches (rotateQuarter c) r

private theorem diagonal_quarterTurn (p : Point) : diagonal (quarterTurn p) = p.1 - p.2 := by
  change -p.2 + p.1 = p.1 - p.2
  omega

private theorem read_rotateQuarter (c : State) (n : ℕ) : read (rotateQuarter c) n = read c n := by
  simp only [read, run_rotateQuarter]
  simp only [rotateQuarter, AddEquiv.symm_apply_apply]

theorem translates_rotateQuarter_iff (c : State) (P : ℕ) (D : Point) :
    TranslatesFrom (rotateQuarter c) P (quarterTurn D) ↔ TranslatesFrom c P D := by
  constructor
  · rintro ⟨hp, hD, trace⟩
    refine ⟨hp, fun h => hD (by simp [h]), ?_⟩
    intro j
    obtain ⟨p, d, b⟩ := trace j
    simp only [run_rotateQuarter] at p d
    refine ⟨quarterTurn.injective ?_, ?_, by simpa only [read_rotateQuarter] using b⟩
    · simpa only [rotateQuarter, map_add] using p
    · have eq : left (run c (P+j)).dir = left (run c j).dir := by
        simpa only [rotateQuarter] using d
      have cancel (h : Dir) : right (left h) = h := by cases h <;> rfl
      simpa only [cancel] using congrArg right eq
  · rintro ⟨hp, hD, trace⟩
    refine ⟨hp, fun h => hD (quarterTurn.injective (by simpa only [map_zero] using h)), ?_⟩
    intro j
    obtain ⟨p, d, b⟩ := trace j
    refine ⟨?_, ?_, by simpa only [read_rotateQuarter] using b⟩
    · simp only [run_rotateQuarter]
      simp only [rotateQuarter, p, map_add]
    · simp only [run_rotateQuarter]
      simp only [rotateQuarter, d]

/-- Allow the x+y or the x-y strip direction, chosen per seed. The proper
rotation preserves first-passage times and transforms x-y into x+y. -/
def EitherDiagonalStripSaving (c : State) : Prop :=
  DiagonalStripSaving c ∨ DiagonalStripSaving (rotateQuarter c)

theorem eitherDiagonalStripSaving_iff_diagonal_translation (c : State) (hfin : FiniteInk c) :
    EitherDiagonalStripSaving c ↔ ∃ T P : ℕ, ∃ D : Point, TranslatesFrom (run c T) P D ∧
      (D.1+D.2 = 0 ∨ D.1-D.2 = 0) := by
  unfold EitherDiagonalStripSaving
  rw [diagonalStripSaving_iff_parallel_translation c hfin,
    diagonalStripSaving_iff_parallel_translation _ (finiteInk_rotateQuarter hfin)]
  constructor
  · rintro (⟨T, P, D, trace, hdir⟩ | ⟨T, P, D, trace, hdir⟩)
    · exact ⟨T, P, D, trace, Or.inl hdir⟩
    · let d := quarterTurn.symm D
      have hd : quarterTurn d = D := quarterTurn.apply_symm_apply D
      rw [run_rotateQuarter, ← hd] at trace
      have hdir' : d.1-d.2 = 0 := by rw [← diagonal_quarterTurn, hd]; exact hdir
      exact ⟨T, P, d, (translates_rotateQuarter_iff _ _ _).mp trace, Or.inr hdir'⟩
  · rintro ⟨T, P, D, trace, hdir | hdir⟩
    · exact Or.inl ⟨T, P, D, trace, hdir⟩
    · apply Or.inr
      refine ⟨T, P, quarterTurn D, ?_, by simpa only [diagonal_quarterTurn] using hdir⟩
      rw [run_rotateQuarter]
      exact (translates_rotateQuarter_iff _ _ _).mpr trace

theorem eitherDiagonalStripSaving_iff_bounded_diagonal (c : State) (hfin : FiniteInk c) :
    EitherDiagonalStripSaving c ↔
      (∃ w : ℕ, ∀ t, ((run c t).pos.1+(run c t).pos.2).natAbs ≤ w) ∨
      (∃ w : ℕ, ∀ t, ((run c t).pos.1-(run c t).pos.2).natAbs ≤ w) := by
  unfold EitherDiagonalStripSaving
  rw [diagonalStripSaving_iff_bounded_diagonal c hfin,
    diagonalStripSaving_iff_bounded_diagonal _ (finiteInk_rotateQuarter hfin)]
  simp only [run_rotateQuarter]
  simp only [rotateQuarter, diagonal_quarterTurn]
  rfl

end Langton
