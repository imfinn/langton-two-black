import Langton.DiagonalTurn
import Langton.SquareStack

/-!
# Combining the four signed diagonal estimates

Multiply the estimate for each negative sign by one factor of r^(N-1).
At every point, the opposite diagonal weights then have product r^(2(N-1)).
A pair contributes at least 2r^(N-1). On the square the sum factors as
the square of twice a one-dimensional geometric series.
-/
namespace Langton.Diagonal

open Finset

noncomputable def weight (r : ℝ) (a b : ℤ) (p : Point) : ℝ := r ^ k a b p

def cells (N : ℕ) : Finset Point := Ico (0:ℤ) N ×ˢ Ico (0:ℤ) N

@[simp] theorem mem_cells {N : ℕ} {p : Point} :
    p ∈ cells N ↔ InBoard N N p := by
  simp only [cells,mem_product,mem_Ico,InBoard,and_assoc]

variable {r C : ℝ}

theorem weight_pos (hr : 0 < r) (a b : ℤ) (p : Point) :
    0 < weight r a b p := zpow_pos hr _

noncomputable def four (r d : ℝ) (p : Point) :=
  weight r 1 1 p + d^2 * weight r (-1) (-1) p +
    d * (weight r 1 (-1) p + weight r (-1) 1 p)

private theorem two_le (x y d : ℝ) (hx : 0 < x) (h : x*y = d^2) :
    2*d ≤ x+y := by
  apply le_of_mul_le_mul_left _ hx
  nlinarith only [h,sq_nonneg (x-d)]

theorem four_lower (hr : 0 < r) {d : ℝ} (hd : 0 ≤ d) (p : Point) :
    4*d ≤ four r d p := by
  have pair (a b : ℤ) : weight r a b p * weight r (-a) (-b) p = 1 := by
    unfold weight k
    rw [← zpow_add₀ hr.ne', show a*p.1+b*p.2+(-a*p.1 + -b*p.2) = 0 by ring,
      zpow_zero]
  have h₁ := two_le _ (d^2 * weight r (-1) (-1) p) d (weight_pos hr 1 1 p)
    (by rw [mul_left_comm,pair,mul_one])
  have h₂ := two_le _ (weight r (-1) 1 p) 1 (weight_pos hr 1 (-1) p)
    (by simpa using pair 1 (-1))
  unfold four
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hd]

private noncomputable def line (r d : ℝ) (x : ℤ) := r^x + d * r^(-x)

private theorem factor (hr : 0 < r) (d : ℝ) (p : Point) :
    four r d p = line r d p.1 * line r d p.2 := by
  simp only [four,line,weight,k,neg_one_mul,one_mul,zpow_add₀ hr.ne']
  ring

private theorem geom_bound (hr : 3/2 ≤ r) (N : ℕ) :
    ∑ j ∈ range N, r^j ≤ 3*r^(N-1) := by
  have hp : 0 < r := by linarith
  cases N with
  | zero => norm_num
  | succ n =>
    rw [Nat.succ_sub_one]
    apply le_of_mul_le_mul_right _ (show 0 < r-1 by linarith)
    rw [geom_sum_mul,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hr (pow_pos hp n).le]

private theorem sum_line (hr : 0 < r) (N : ℕ) :
    ∑ x ∈ Ico (0:ℤ) N, line r (r^(N-1)) x = 2 * ∑ j ∈ range N, r^j := by
  calc
    _ = ∑ j ∈ range N, (r^j + r^(N-1-j)) := by
      symm
      refine sum_bij (fun j _ => (j:ℤ)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [mem_range] at hj
        apply mem_Ico.mpr
        change (0:ℤ) ≤ j ∧ (j:ℤ) < N
        omega
      · intro i _ j _ hij; change (i:ℤ) = j at hij; omega
      · intro x hx
        rw [mem_Ico] at hx
        exact ⟨x.toNat,mem_range.mpr (by omega),Int.toNat_of_nonneg hx.1⟩
      · intro j hj
        rw [mem_range] at hj
        unfold line
        rw [zpow_natCast,← zpow_natCast r (N-1-j),
          show ((N-1-j : ℕ):ℤ) = ((N-1 : ℕ):ℤ) + -(j:ℤ) by omega,
          zpow_add₀ hr.ne',zpow_natCast]
    _ = _ := by rw [sum_add_distrib,sum_range_reflect (fun j => r^j) N,two_mul]

theorem four_upper (hr : 3/2 ≤ r) (N : ℕ) :
    ∑ p ∈ cells N, four r (r^(N-1)) p ≤ (6*r^(N-1))^2 := by
  have hp : 0 < r := by linarith
  simp only [cells,sum_product,factor hp]
  rw [← sum_mul_sum,sum_line hp,← sq]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [geom_bound hr N]

theorem sum_bound (hr : 3/2 ≤ r) (hc : 0 ≤ C) (N : ℕ) (s : State) (n : ℕ)
    (h : ∀ a b : ℤ, Sign a b →
      ∑ i ∈ range n, weight r a b (run s i).pos ≤
        C * ∑ p ∈ cells N, weight r a b p) :
    (n:ℝ) ≤ 9*C*r^(N-1) := by
  have hp : 0 < r := by linarith
  let d := r^(N-1)
  have hd : 0 < d := pow_pos hp _
  have combine :
      ∑ i ∈ range n, four r d (run s i).pos ≤ C * ∑ p ∈ cells N, four r d p := by
    simp only [four,sum_add_distrib,← mul_sum]
    have one := h 1 1 (by unfold Sign; decide)
    have two := mul_le_mul_of_nonneg_left (h (-1) (-1) (by unfold Sign; decide)) (sq_nonneg d)
    have three := mul_le_mul_of_nonneg_left
      (add_le_add (h 1 (-1) (by unfold Sign; decide)) (h (-1) 1 (by unfold Sign; decide))) hd.le
    linarith only [one,two,three]
  have upper : (n:ℝ) * (4*d) ≤ C * (6*d)^2 := by
    apply le_trans _ (combine.trans (mul_le_mul_of_nonneg_left (four_upper hr N) hc))
    rw [← nsmul_eq_mul,← card_range n,← sum_const,card_range]
    exact sum_le_sum fun i _ => four_lower hp hd.le (run s i).pos
  apply le_of_mul_le_mul_right _ (show 0 < 4*d by positivity)
  change (n:ℝ)*(4*d) ≤ 9*C*d*(4*d)
  linarith only [upper]

end Langton.Diagonal
