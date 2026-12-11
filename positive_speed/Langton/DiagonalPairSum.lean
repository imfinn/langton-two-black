import Langton.DiagonalSum

/-!
# A pair of exponential weights on the four signed diagonals

Each diagonal coordinate is centered at the middle of the observation
square. For both rates the sum of the four centered weights is at
least four at each point. Its sum over the board costs at most 36
times the largest individual weight. This allows an additive loss of
one half per turn in each of the four directional estimates.
-/
namespace Langton.Diagonal
open Finset

def c (a b : ℤ) (N : ℕ) : ℤ := ((a+b)/2) * ((N-1 : ℕ) : ℤ)

noncomputable def wt (R : ℝ) (a b : ℤ) (N : ℕ) (p : Point) : ℝ :=
  R ^ (k a b p - c a b N)

private noncomputable def centered (R : ℝ) (N : ℕ) (p : Point) : ℝ :=
  wt R 1 1 N p + wt R (-1) (-1) N p + wt R 1 (-1) N p + wt R (-1) 1 N p

variable {T Q C R : ℝ}

theorem wt_pos (hr : 0 < R) (a b : ℤ) (N : ℕ) (p : Point) :
    0 < wt R a b N p := zpow_pos hr _

private theorem scaled (hr : 0 < R) (N : ℕ) (p : Point) :
    R^(N-1) * centered R N p = four R (R^(N-1)) p := by
  have pp : c 1 1 N = ((N-1 : ℕ):ℤ) := by norm_num [c]
  have mm : c (-1) (-1) N = -((N-1 : ℕ):ℤ) := by norm_num [c]
  have pm : c 1 (-1) N = 0 := by norm_num [c]
  have mp : c (-1) 1 N = 0 := by norm_num [c]
  simp only [centered,wt,pp,mm,pm,mp,sub_zero,sub_neg_eq_add,zpow_add₀ hr.ne',
    zpow_sub₀ hr.ne',zpow_natCast,four,weight]
  have hp := pow_pos hr (N-1)
  field_simp
  ring

private theorem centered_lower (hr : 0 < R) (N : ℕ) (p : Point) :
    4 ≤ centered R N p := by
  have hp := pow_pos hr (N-1)
  apply le_of_mul_le_mul_left _ hp
  rw [scaled hr,mul_comm _ (4:ℝ)]
  exact four_lower hr hp.le p

private theorem centered_upper (hr : 3/2 ≤ R) (N : ℕ) :
    ∑ p ∈ cells N, centered R N p ≤ 36 * R^(N-1) := by
  have pos : 0 < R := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos pos (N-1))
  rw [mul_sum]
  simp only [scaled pos]
  exact (four_upper hr N).trans (by apply le_of_eq; ring)

theorem pair_sum_bound (ht : 3/2 ≤ T) (htq : T ≤ Q) (hc : 0 ≤ C)
    (N : ℕ) (s : State) (n : ℕ)
    (h : ∀ a b : ℤ, Sign a b →
      ∑ i ∈ range n, (wt T a b N (run s i).pos - 1/2) ≤
        C * ∑ p ∈ cells N, (wt Q a b N p + wt T a b N p)) :
    (n:ℝ) ≤ 36*C*Q^(N-1) := by
  have pos : 0 < T := by linarith
  have lower : 2 * (n:ℝ) ≤ ∑ i ∈ range n, (centered T N (run s i).pos - 2) := by
    have h₂ : (∑ _ ∈ range n, (2:ℝ)) = 2 * n := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
    rw [← h₂]
    apply sum_le_sum
    intro i _
    linarith only [centered_lower pos N (run s i).pos]
  have middle :
      ∑ i ∈ range n, (centered T N (run s i).pos - 2) ≤
        C * (∑ p ∈ cells N, centered Q N p + ∑ p ∈ cells N, centered T N p) := by
    have pp := h 1 1 (by unfold Sign; decide)
    have mm := h (-1) (-1) (by unfold Sign; decide)
    have pm := h 1 (-1) (by unfold Sign; decide)
    have mp := h (-1) 1 (by unfold Sign; decide)
    simp only [centered,sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
      at pp mm pm mp ⊢
    linarith only [pp,mm,pm,mp]
  have top := add_le_add (centered_upper (ht.trans htq) N) (centered_upper ht N)
  have mono := pow_le_pow_left₀ pos.le htq (N-1)
  have both := (lower.trans middle).trans (mul_le_mul_of_nonneg_left top hc)
  linarith only [both,mul_le_mul_of_nonneg_left mono hc]

end Langton.Diagonal
