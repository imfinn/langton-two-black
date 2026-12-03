import Langton.Uniform

namespace Langton

/-- The sup-norm distance from the initial head, in lattice units. -/
def escapeRadius (c : State) (n : ℕ) : ℕ :=
  max (relPos c n).1.natAbs (relPos c n).2.natAbs

theorem project_relPos_le_escapeRadius (c : State) (n : ℕ) (a : Dir) :
    project a (relPos c n) ≤ (escapeRadius c n : ℤ) := by
  let p := relPos c n
  have hx : (p.1.natAbs : ℤ) ≤ (escapeRadius c n : ℤ) := by
    exact_mod_cast le_max_left p.1.natAbs p.2.natAbs
  have hy : (p.2.natAbs : ℤ) ≤ (escapeRadius c n : ℤ) := by
    exact_mod_cast le_max_right p.1.natAbs p.2.natAbs
  cases a with
  | east => exact le_trans Int.le_natAbs hx
  | north => exact le_trans Int.le_natAbs hy
  | west =>
    refine le_trans ?_ hx
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -p.1))
  | south =>
    refine le_trans ?_ hy
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -p.2))

/-- One of the four signed coordinates attains the sup-norm distance. -/
theorem exists_project_relPos_eq_escapeRadius (c : State) (n : ℕ) :
    ∃ a : Dir, project a (relPos c n) = (escapeRadius c n : ℤ) := by
  let p := relPos c n
  have signedAbs (x : ℤ) : x = (x.natAbs : ℤ) ∨ -x = (x.natAbs : ℤ) := by
    by_cases hx : 0 ≤ x
    · exact Or.inl (Int.natAbs_of_nonneg hx).symm
    · exact Or.inr (by
        have h := Int.natAbs_of_nonneg (a := -x) (by omega)
        simpa only [Int.natAbs_neg] using h.symm)
  unfold escapeRadius
  change ∃ a : Dir, project a p = (↑(max p.1.natAbs p.2.natAbs) : ℤ)
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · rw [max_eq_right h]
    rcases signedAbs p.2 with hy | hy
    · exact ⟨.north, hy⟩
    · exact ⟨.south, hy⟩
  · rw [max_eq_left h]
    rcases signedAbs p.1 with hx | hx
    · exact ⟨.east, hx⟩
    · exact ⟨.west, hx⟩

theorem escapeRadius_le_time (c : State) (n : ℕ) : escapeRadius c n ≤ n := by
  have bound (a : Dir) (t : ℕ) : project a (relPos c t) ≤ (t : ℤ) := by
    induction t with
    | zero => simp [relPos, run]
    | succ t ih =>
      simp only [relPos, map_sub, Nat.cast_succ] at ih ⊢
      have h := (project_step a c t).2
      omega
  obtain ⟨a, ha⟩ := exists_project_relPos_eq_escapeRadius c n
  exact_mod_cast ha ▸ bound a n

/-- A seed-dependent linear time bound for reaching arbitrarily large radii. -/
def LinearlyReachesLargeRadii (c : State) : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ R₀ : ℕ, ∃ R ≥ R₀, ∃ n ≤ A * R, R ≤ escapeRadius c n

/-- Reaching distance R within A * R steps for arbitrarily large R is
equivalent to positive upper escape speed. This holds for arbitrary boards. -/
theorem positiveUpperEscape_iff_linear_radius_times (c : State) :
    PositiveUpperEscape c ↔ LinearlyReachesLargeRadii c := by
  constructor
  · rintro ⟨a, ε, hε, fast⟩
    obtain ⟨A, hA⟩ := exists_nat_ge (1 / ε)
    have hAε : 1 ≤ (A : ℝ) * ε := (div_le_iff₀ hε).mp hA
    have hApos : 0 < A := by
      have h : (0 : ℝ) < (A : ℝ) := lt_of_lt_of_le (by positivity : 0 < 1 / ε) hA
      exact_mod_cast h
    refine ⟨A, hApos, ?_⟩
    intro R₀
    obtain ⟨N, hN⟩ := exists_nat_ge ((R₀ : ℝ) / ε)
    obtain ⟨n, hn, hfast⟩ := fast N
    rw [← map_sub] at hfast
    have hproj : ((project a (relPos c n) : ℤ) : ℝ) ≤ (escapeRadius c n : ℝ) := by
      exact_mod_cast project_relPos_le_escapeRadius c n a
    have hdistance : (R₀ : ℝ) ≤ (escapeRadius c n : ℝ) := calc
      (R₀ : ℝ) ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp hN
      _ ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hε.le
      _ ≤ (escapeRadius c n : ℝ) := by rw [mul_comm]; exact hfast.trans hproj
    have htime : (n : ℝ) ≤ (A : ℝ) * (escapeRadius c n : ℝ) := calc
      (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
      _ ≤ ((A : ℝ) * ε) * (n : ℝ) := mul_le_mul_of_nonneg_right hAε (by positivity)
      _ ≤ (A : ℝ) * (escapeRadius c n : ℝ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hfast.trans hproj) (Nat.cast_nonneg A)
    exact ⟨escapeRadius c n, by exact_mod_cast hdistance, n,
      by exact_mod_cast htime, le_rfl⟩
  · rintro ⟨A, hA, reach⟩
    by_contra hn
    unfold PositiveUpperEscape at hn
    push_neg at hn
    let ε : ℝ := 1 / (A : ℝ)
    have hAreal : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    have slow (a : Dir) := hn a ε (by dsimp [ε]; positivity)
    choose cutoff hcutoff using slow
    let M := Finset.univ.sup cutoff
    obtain ⟨R, hR, n, htime, hradius⟩ := reach M
    have hnM : M ≤ n := hR.trans (hradius.trans (escapeRadius_le_time c n))
    obtain ⟨a, ha⟩ := exists_project_relPos_eq_escapeRadius c n
    have hcut : cutoff a ≤ M := Finset.le_sup (Finset.mem_univ a)
    have hlower := hcutoff a n (hcut.trans hnM)
    rw [← map_sub] at hlower
    change ((project a (relPos c n) : ℤ) : ℝ) < ε * (n : ℝ) at hlower
    rw [ha, Int.cast_natCast] at hlower
    have htime' : (n : ℝ) ≤ (A : ℝ) * (escapeRadius c n : ℝ) := by
      exact_mod_cast htime.trans (Nat.mul_le_mul_left A hradius)
    have hupper : ε * (n : ℝ) ≤ (escapeRadius c n : ℝ) := by
      rw [show ε * (n : ℝ) = (n : ℝ) / (A : ℝ) by simp [ε, div_eq_mul_inv, mul_comm]]
      exact (div_le_iff₀ hAreal).mpr (by simpa only [mul_comm] using htime')
    exact (not_lt_of_ge hupper) hlower

private theorem pos_at_period_multiple {c : State} {P : ℕ} {D : Point}
    (h : TranslatesFrom c P D) (k : ℕ) : (run c (P * k)).pos = c.pos + k • D := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (P * k) P, (h.2.2 (P * k)).1, ih, succ_nsmul]
    abel

/-- Eventual translation gives a linear bound for reaching every positive radius. -/
theorem EventuallyTranslating.linear_radius_times {c : State} (h : EventuallyTranslating c) :
    ∃ A : ℕ, 0 < A ∧ ∀ R : ℕ, 0 < R → ∃ n ≤ A * R, R ≤ escapeRadius c n := by
  obtain ⟨onset, P, D, ht⟩ := h
  have axis : ∃ a : Dir, 0 < project a D := by
    by_contra h
    have bound (a : Dir) : project a D ≤ 0 := le_of_not_gt fun ha => h ⟨a, ha⟩
    have he := bound .east
    have hw := bound .west
    have hn := bound .north
    have hs := bound .south
    change D.1 ≤ 0 at he
    change -D.1 ≤ 0 at hw
    change D.2 ≤ 0 at hn
    change -D.2 ≤ 0 at hs
    exact ht.2.1 (Prod.ext (by change D.1 = 0; omega) (by change D.2 = 0; omega))
  obtain ⟨a, ha⟩ := axis
  let offset := project a ((run c onset).pos - c.pos)
  let B := offset.natAbs
  let A := onset + P * (B + 1)
  have hB : -(B : ℤ) ≤ offset := by
    simpa only [B, Int.natAbs_neg, neg_neg] using
      neg_le_neg (Int.le_natAbs (a := -offset))
  have hP := ht.1
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro R hR
  let k := R + B
  let n := onset + P * k
  refine ⟨n, ?_, ?_⟩
  · have honset : onset ≤ onset * R := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left onset hR
    have hconstant : B ≤ B * R := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left B hR
    have hk : k ≤ (B + 1) * R := by
      simp only [k, Nat.add_mul, Nat.one_mul]
      omega
    calc
      n ≤ onset * R + P * ((B + 1) * R) :=
        Nat.add_le_add honset (Nat.mul_le_mul_left P hk)
      _ = A * R := by dsimp [A]; ring
  · have hrel : project a (relPos c n) = offset + (k : ℤ) * project a D := by
      dsimp [relPos, n, offset]
      rw [run_add, pos_at_period_multiple ht k, map_sub, map_add, map_sub,
        map_nsmul, nsmul_eq_mul]
      ring
    have hgain : (k : ℤ) ≤ (k : ℤ) * project a D := by
      have hd : 1 ≤ project a D := by omega
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg k)
    have hproj := project_relPos_le_escapeRadius c n a
    rw [hrel] at hproj
    push_cast [k] at hgain hproj
    omega

/-- A nonzero translating period forces positive upper escape speed. -/
theorem EventuallyTranslating.positiveUpperEscape {c : State} (h : EventuallyTranslating c) :
    PositiveUpperEscape c := by
  obtain ⟨A, hA, reach⟩ := h.linear_radius_times
  apply (positiveUpperEscape_iff_linear_radius_times c).2
  exact ⟨A, hA, fun R₀ => ⟨R₀ + 1, by omega, reach (R₀ + 1) (by omega)⟩⟩

/-- On finite seeds, the speed hypothesis is exactly equivalent to eventual translation. -/
theorem eventuallyTranslating_iff_positiveUpperEscape (c : State) (hfin : FiniteInk c) :
    EventuallyTranslating c ↔ PositiveUpperEscape c :=
  ⟨EventuallyTranslating.positiveUpperEscape, positive_speed_translates c hfin⟩

theorem eventuallyTranslating_iff_linear_radius_times (c : State) (hfin : FiniteInk c) :
    EventuallyTranslating c ↔ LinearlyReachesLargeRadii c :=
  (eventuallyTranslating_iff_positiveUpperEscape c hfin).trans
    (positiveUpperEscape_iff_linear_radius_times c)

end Langton
