import Langton.SquareTimeDelannoy

/-!
Diagonal growth of the weighted Delannoy recurrence. Everything here is
integer arithmetic. The key identity is equality of the two weighted
first differences. It implies the three-term Legendre recurrence without
using power series or taking limits.
-/

namespace Langton.SquareTime

theorem D_symm (m n : ℕ) : D m n = D n m := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    induction n with
    | zero => simp
    | succ n hn => rw [D_succ, D_succ n m, ih, ih, hn, add_comm (D n (m+1))]

theorem D_one (n : ℕ) : D 1 n = 4 * (n:ℤ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [D_succ 0 n,ih]; simp; ring

theorem D_difference (m n : ℕ) :
    ((m:ℤ)+1) * (D (m+1) n + 3 * D m n) =
      ((n:ℤ)+1) * (D m (n+1) + 3 * D m n) := by
  induction m generalizing n with
  | zero => simp [D_one]; ring
  | succ m ih =>
    induction n with
    | zero => rw [D_symm (m+1) 1]; simp [D_one]; ring
    | succ n hn =>
      have h1 := ih (n+1)
      have h2 := ih n
      simp only [D_succ, Nat.cast_succ] at h1 h2 hn ⊢
      linear_combination h1 + hn + 3*h2

theorem D_diagonal (n : ℕ) : D (n+1) (n+1) = 2 * D (n+1) n + 3 * D n n := by
  rw [D_succ, D_symm n (n+1)]; ring

theorem D_legendre (n : ℕ) :
    ((n:ℤ)+2) * D (n+2) (n+2) + 9 * ((n:ℤ)+1) * D n n =
    (10*(n:ℤ)+15) * D (n+1) (n+1) := by
  have h := D_difference (n+1) n
  rw [Nat.cast_succ] at h
  rw [D_diagonal (n+1), D_succ (n+1) n, D_diagonal n]
  rw [D_diagonal n] at h
  linear_combination 2*h

theorem D_ratio_upper (n : ℕ) :
    (2*(n:ℤ)+4) * D (n+2) (n+2) ≤ (18*(n:ℤ)+27) * D (n+1) (n+1) := by
  induction n with
  | zero => norm_num [D]
  | succ n ih =>
    push_cast
    have h := D_legendre (n+1)
    push_cast at h
    have hle : D (n+2) (n+2) ≤ 9 * D (n+1) (n+1) := by
      apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℤ)+4 by omega)
      linarith [D_pos (n+1) (n+1)]
    linarith

theorem D_diag_succ_le (r : ℕ) : D (r+1) (r+1) ≤ 9 * D r r := by
  cases r with
  | zero => norm_num [D]
  | succ r =>
    apply le_of_mul_le_mul_left _ (show 0 < 2*(r:ℤ)+4 by omega)
    linarith [D_ratio_upper r, D_pos (r+1) (r+1)]

theorem D_ratio_lower (n : ℕ) :
    (18*(n:ℤ)+18) * D (n+1) (n+1) ≤ (2*(n:ℤ)+3) * D (n+2) (n+2) := by
  induction n with
  | zero => norm_num [D]
  | succ n ih =>
    push_cast
    have h := D_legendre (n+1)
    push_cast at h
    have h1 := mul_le_mul_of_nonneg_left ih
      (show 0 ≤ (2*(n:ℤ)+5)*((n:ℤ)+2) by positivity)
    have h2 := congrArg (fun t : ℤ => 2*((n:ℤ)+1)*(2*n+5)*t) h
    have h3 := mul_nonneg (show 0 ≤ 7*(n:ℤ)+4 by omega) (D_pos (n+2) (n+2)).le
    apply le_of_mul_le_mul_left _ (show 0 < 2*((n:ℤ)+1)*(n+3) by positivity)
    dsimp only at h2
    linarith only [h1,h2,h3]

/-- Squared bounds avoid a rounding convention for the square root. -/
theorem D_sq_upper (r : ℕ) :
    (2*(r:ℤ)+1)*(D r r)^2 ≤ 81^r := by
  cases r with
  | zero => norm_num [D]
  | succ n =>
    induction n with
    | zero => norm_num [D]
    | succ n ih =>
      have hs := pow_le_pow_left₀
        (mul_nonneg (by positivity) (D_pos _ _).le) (D_ratio_upper n) 2
      rw [pow_succ 81 (n+1)]
      apply le_trans _ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℤ) ≤ 81))
      push_cast
      apply le_of_mul_le_mul_left _ (show 0 < (2*(n:ℤ)+4)^2 by positivity)
      have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*(n:ℤ)+5 by omega)
      have h2 := mul_nonneg (show 0 ≤ 2*(n:ℤ)+3 by omega) (sq_nonneg (D (n+1) (n+1)))
      linarith only [h1,h2]

private theorem D_sq_lower_aux (n : ℕ) :
    (81:ℤ)^(n+2) ≤ 7 * ((n:ℤ)+1) * (D (n+2) (n+2))^2 := by
  induction n with
  | zero => norm_num [D]
  | succ n ih =>
    have hs := pow_le_pow_left₀
      (mul_nonneg (by positivity) (D_pos _ _).le) (D_ratio_lower (n+1)) 2
    rw [show n.succ+2 = n+2+1 by omega,pow_succ]
    apply le_trans (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℤ) ≤ 81))
    push_cast at hs ⊢
    apply le_of_mul_le_mul_left _ (show 0 < (2*(n:ℤ)+5)^2 by positivity)
    have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 7*((n:ℤ)+2) by omega)
    have h2 := mul_nonneg (show 0 ≤ 3*(n:ℤ)+7 by omega) (sq_nonneg (D (n+2) (n+2)))
    linarith only [h1,h2]

theorem D_sq_lower (r : ℕ) :
    (81:ℤ)^r ≤ 7 * ((r:ℤ)+1) * (D r r)^2 := by
  match r with
  | 0 | 1 => norm_num [D]
  | n+2 =>
    apply le_trans (D_sq_lower_aux n)
    exact mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)

end Langton.SquareTime
