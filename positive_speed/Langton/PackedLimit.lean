import Langton.PackedSquare

/-! Cubic normalization of the reflected stack and of the maximum over all
seeds. No bound on the onset of a highway is asserted here. -/
namespace Langton
open Filter
open scoped ENNReal Topology

def Packed.clock (N : ℕ) := Packed.duration ((N-13)/4) ((N+1)/8)

theorem Packed.clock_spec (N : ℕ) (hN : 26 ≤ N) :
    ∃ s, StartsIn N N s ∧ FirstExit N N s (Packed.clock N) ∧
      5*(N-8)^3 ≤ 16*Packed.clock N ∧ 16*Packed.clock N ≤ 5*N^3 := by
  unfold Packed.clock
  obtain ⟨s,hs,ht⟩ := Packed.stack (n:=(N-13)/4) (m:=(N+1)/8) (N:=N)
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨s,hs,ht,Packed.clock_lower N hN,Packed.duration_upper (by omega) (by omega)⟩

private theorem scaled_limit : Tendsto (fun n : ℕ => 5*((1:ℝ)-8/n)^3 / 16) atTop (𝓝 (5/16)) := by
  have hr : Tendsto (fun n : ℕ => (8:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using ((((tendsto_const_nhds (x:=(1:ℝ))).sub hr).pow 3).const_mul 5).div_const 16

private theorem scaled_lower {n t : ℕ} (hn : 26 ≤ n) (lo : 5*(n-8)^3 ≤ 16*t) :
    5*((1:ℝ)-8/n)^3 / 16 ≤ (t:ℝ)/(n:ℝ)^3 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he := (Nat.cast_le (α:=ℝ)).mpr lo
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega : 8 ≤ n)] at he
  push_cast at he
  rw [show (1:ℝ)-8/n = ((n:ℝ)-8)/n by field_simp,div_pow,← mul_div_assoc,div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    (by linarith)) (pow_pos hn' 3).le

/-- The specified family has an exact leading coefficient. -/
theorem Packed.clock_limit :
    Tendsto (fun N : ℕ => (Packed.clock N:ℝ)/(N:ℝ)^3) atTop (𝓝 (5/16)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' scaled_limit tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 26] with n hn
    exact scaled_lower hn (Packed.clock_lower n hn)
  · filter_upwards [eventually_ge_atTop 26] with n hn
    obtain ⟨_,_,_,_,hi⟩ := Packed.clock_spec n hn
    have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hu : 16*(Packed.clock n:ℝ) ≤ 5*(n:ℝ)^3 := by exact_mod_cast hi
    exact (div_le_iff₀ (pow_pos pn 3)).mpr (by linarith)

/-- A lower limit for the unrestricted maximum, valid without an a priori upper bound. -/
theorem unrestricted_square_liminf_five_sixteenths :
    (5:ℝ≥0∞)/16 ≤ liminf
      (fun n : ℕ => (unrestrictedSquareExit n:ℝ≥0∞)/(n:ℝ≥0∞)^3) atTop := by
  have hl := (ENNReal.tendsto_ofReal scaled_limit).liminf_eq
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<16),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat] at hl
  rw [←hl]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 26] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh := ENNReal.ofReal_le_ofReal (scaled_lower hn (Packed.square_lower n hn))
  rw [ENNReal.ofReal_div_of_pos (pow_pos hn' 3),ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow hn'.le, ENNReal.ofReal_natCast] at hh
  exact hh

end Langton
