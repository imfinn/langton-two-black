import Langton.DiagonalBack

/-! A pair of exponential weights can pay a uniform amount together.
The second term may have a small deficit exactly where the leading term
has a large surplus. -/

namespace Langton.Diagonal

noncomputable def alpha : ℝ := (3+Real.sqrt 17)/4
noncomputable def slow : ℝ := 3/2

theorem alpha_bounds : slow ≤ alpha ∧ alpha ≤ 2 := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  have nn := Real.sqrt_nonneg 17
  unfold slow alpha
  constructor <;> nlinarith

theorem alpha_sq : 2*alpha^2 = 3*alpha + 1 := by
  unfold alpha
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)]


/-- A positive unit from the slow term or a large surplus from the
fast term. The slack of one half covers the small negative tail. -/
theorem pair_gain {x y : ℝ} (z : ℤ)
    (h : (0 ≤ x ∧ 1 ≤ y) ∨ (100000 ≤ x ∧ -50 ≤ y)) :
    slow ^ z - 1/2 ≤ alpha ^ z * x + slow ^ z * y := by
  have hs : 1 ≤ slow := by norm_num [slow]
  have hs' : 0 < slow := by linarith
  have ha : 0 < alpha := hs'.trans_le alpha_bounds.1
  have ps := zpow_pos hs' z
  have pa := zpow_pos ha z
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
  · linarith only [mul_nonneg pa.le hx,mul_le_mul_of_nonneg_left hy ps.le]
  have gain : 51 * slow^z ≤ 100000 * alpha^z + 1/2 := by
    by_cases hz : z ≤ -12
    · have tail : 51 * slow ^ (-12:ℤ) ≤ 1/2 := by norm_num [slow]
      linarith only [tail, zpow_le_zpow_right₀ hs hz, pa]
    · have lo : (-11:ℤ) ≤ z := by omega
      have ratio : 1 ≤ alpha/slow := (one_le_div hs').mpr alpha_bounds.1
      have br : alpha/slow ≤ 4/3 := by
        rw [div_le_iff₀ hs',slow]
        linarith only [alpha_bounds.2]
      have p : (4/3:ℝ)^(-11:ℤ) ≤ (alpha/slow)^z := by
        refine le_trans ?_ (zpow_le_zpow_right₀ ratio lo)
        rw [zpow_neg,zpow_neg]
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (by simpa using pow_le_pow_left₀ (by positivity : 0 ≤ alpha/slow) br 11)
      rw [div_zpow,div_zpow,le_div_iff₀ ps] at p
      norm_num at p
      linarith only [p,ps]
  linarith only [gain,mul_le_mul_of_nonneg_left hx pa.le,mul_le_mul_of_nonneg_left hy ps.le]

end Langton.Diagonal
