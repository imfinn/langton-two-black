import Langton.TwinCubic

/-! The square with arbitrary initial ink has first-exit liminf at least 1/4
after cubic normalization. The construction constrains the orbit through
first exit only. -/
namespace Langton

open Filter
open scoped ENNReal Topology

theorem unrestricted_square_liminf_quarter :
    (1:ℝ≥0∞)/4 ≤ liminf
      (fun n : ℕ => (unrestrictedSquareExit n:ℝ≥0∞)/(n:ℝ≥0∞)^3) atTop := by
  have hr : Tendsto (fun n : ℕ => (9:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => ((1:ℝ)-9/n)^3 / 4) atTop (𝓝 (1/4)) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub hr).pow 3).div_const 4
  have hl' := (ENNReal.tendsto_ofReal hl).liminf_eq
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4),
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hl'
  rw [←hl']
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 15] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h : ((n:ℝ)-9)^3 ≤ 4 * (unrestrictedSquareExit n:ℝ) := by
    have he := (Nat.cast_le (α:=ℝ)).mpr (Twin.square_lower n hn)
    rw [Nat.cast_pow,Nat.cast_sub (by omega : 9 ≤ n)] at he
    push_cast at he
    exact he
  have hu : ((1:ℝ)-9/n)^3/4 ≤ (unrestrictedSquareExit n:ℝ)/(n:ℝ)^3 := by
    rw [show (1:ℝ)-9/n = ((n:ℝ)-9)/n by field_simp, div_pow, div_right_comm]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
      (by linarith)) (pow_pos hn' 3).le
  have hh := ENNReal.ofReal_le_ofReal hu
  rw [ENNReal.ofReal_div_of_pos (pow_pos hn' 3),ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow hn'.le, ENNReal.ofReal_natCast] at hh
  exact hh

end Langton
