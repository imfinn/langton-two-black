import Langton.TwinCubic

/-!
# The largest value of the rarer pair count on a square

Each admissible starting state determines a unique first exit, hence
a unique value of min(WW, BB). On every nonempty board the maximum is
attained. It eventually exceeds every real constant times the area.
-/

namespace Langton.Twin
open PairChronology Filter Asymptotics

def rarerCounts (N : ℕ) : Set ℕ :=
  Times N N (fun s r => ∃ t, FirstExit N N s t ∧ rarer s t = r)

noncomputable def maxRarer (N : ℕ) : ℕ := sSup (rarerCounts N)

theorem rarerCounts_finite (N : ℕ) : (rarerCounts N).Finite := by
  apply times_finite
  rintro s _ _ ⟨t, ht, rfl⟩ ⟨u, hu, rfl⟩
  exact congrArg (rarer s) (IsLeast.unique ht hu)

theorem rarer_le_maxRarer {N t : ℕ} {s : State} (hs : StartsIn N N s)
    (ht : FirstExit N N s t) : rarer s t ≤ maxRarer N :=
  le_csSup (rarerCounts_finite N).bddAbove ⟨s, hs, t, ht, rfl⟩

theorem maxRarer_zero : maxRarer 0 = 0 := by
  have empty : rarerCounts 0 = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨_, s, hs, _⟩
    have h := hs.1
    unfold InBoard at h
    omega
  simp [maxRarer, empty]

theorem maxRarer_attained (N : ℕ) (hN : 0 < N) :
    IsGreatest (rarerCounts N) (maxRarer N) := by
  let s : State := ⟨fun _ => false, (0,0), .north⟩
  have hs : StartsIn N N s := by simp [s, StartsIn, InBoard, hN]
  obtain ⟨t, ht, _⟩ := square_firstExit s N
  have nonempty : (rarerCounts N).Nonempty := ⟨_, s, hs, t, ht, rfl⟩
  have bd := (rarerCounts_finite N).bddAbove
  exact ⟨Nat.sSup_mem nonempty bd, fun _ hr => le_csSup bd hr⟩

theorem maxRarer_cubic (N : ℕ) (hN : 76 ≤ N) : N^3 ≤ 40 * maxRarer N := by
  obtain ⟨s, t, hs, ht, lo⟩ := cubic_rarer N hN
  exact lo.trans (Nat.mul_le_mul_left _ (rarer_le_maxRarer hs ht))

theorem maxRarer_cubic_real (N : ℕ) (hN : 76 ≤ N) :
    (N : ℝ)^3 / 40 ≤ maxRarer N := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 40), mul_comm]
  exact_mod_cast maxRarer_cubic N hN

/-- Equivalently, the maximum is Ω(N³). -/
theorem cubic_isBigO_maxRarer :
    (fun N : ℕ => (N : ℝ)^3) =O[atTop] (fun N : ℕ => (maxRarer N : ℝ)) := by
  apply IsBigO.of_bound 40
  filter_upwards [eventually_ge_atTop 76] with N hN
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 3)]
  exact_mod_cast maxRarer_cubic N hN

theorem eventually_lt_maxRarer (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ)^2 < maxRarer N := by
  have large : ∀ᶠ N : ℕ in atTop, 40*C < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (40*C))
  filter_upwards [eventually_ge_atTop 76, large] with N hN h
  have pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply lt_of_lt_of_le _ (maxRarer_cubic_real N hN)
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 40)]
  calc
    _ = 40*C * (N : ℝ)^2 := by ring
    _ < (N : ℝ) * (N : ℝ)^2 := mul_lt_mul_of_pos_right h (pow_pos pos _)
    _ = _ := by ring

theorem maxRarer_not_isBigO :
    ¬ (fun N : ℕ => (maxRarer N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ)^2) := by
  intro h
  obtain ⟨C, hc⟩ := h.bound
  obtain ⟨N, hi, lo⟩ := (hc.and (eventually_lt_maxRarer C)).exists
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (sq_nonneg (N : ℝ))] at hi
  exact (not_lt_of_ge hi) lo

end Langton.Twin
