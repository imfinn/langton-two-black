import Langton.DiagonalCertificate
import Langton.DiagonalClock
import Langton.SquareCubic

/-!
# Uniform exponential upper bound with base strictly below two
The hypothesis constrains the trajectory up to but excluding the exit.
The coloured field outside the square is irrelevant.
-/
namespace Langton
open Diagonal Filter Asymptotics

theorem square_diagonal_prefix (N : ℕ) (s : State) (t : ℕ)
    (stay : ∀ i < t, InBoard N N (run s i).pos) :
    (t:ℝ) ≤ 1 + 2285109 * (57/32:ℝ)^(N-1) := by
  cases t with
  | zero => simp only [Nat.cast_zero]; positivity
  | succ n =>
    have est := Table.duration signTable_valid N s n
      (fun i hi => stay i (Nat.lt_succ_of_le hi))
    norm_num [Table.rate,signTable] at est
    push_cast
    linarith

theorem square_diagonal_upper (N : ℕ) (s : State) (t : ℕ) (ht : FirstExit N N s t) :
    (t:ℝ) ≤ 1 + 2285109 * (57/32:ℝ)^(N-1) := by
  apply square_diagonal_prefix N s
  intro i hi
  by_contra ho
  exact (not_le.mpr hi) (ht.2 ho)

/-- Applies to the same unrestricted extremum as the cubic lower bound. -/
theorem unrestricted_square_diagonal (N : ℕ) :
    (unrestrictedSquareExit N : ℝ) ≤ 1 + 2285109 * (57/32:ℝ)^(N-1) := by
  by_cases h : (allSquareExits N).Nonempty
  · have finite : (allSquareExits N).Finite :=
      times_finite N N (fun _ _ _ a b => IsLeast.unique a b)
    have att : unrestrictedSquareExit N ∈ allSquareExits N := Nat.sSup_mem h finite.bddAbove
    obtain ⟨s, _, ht⟩ := att
    exact square_diagonal_upper N s _ ht
  · rw [unrestrictedSquareExit, Set.not_nonempty_iff_eq_empty.mp h]
    simp only [show sSup (∅ : Set ℕ) = 0 by simp, Nat.cast_zero]
    positivity

theorem square_exit_bigO :
    (fun n : ℕ => (unrestrictedSquareExit n:ℝ)) =O[atTop] (fun n : ℕ => (57/32:ℝ)^n) := by
  apply IsBigO.of_bound 2285110
  filter_upwards with n
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
    abs_of_pos (show 0 < (57/32:ℝ)^n by positivity)]
  have h₁ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 57/32) (Nat.sub_le n 1)
  have h₂ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 57/32) (n := n)
  linarith only [h₁,h₂,unrestricted_square_diagonal n]

theorem square_best_bounds (N : ℕ) (hN : 26 ≤ N) :
    (N-25)^3 + 720 ≤ 10 * unrestrictedSquareExit N ∧
    (unrestrictedSquareExit N : ℝ) ≤ 1 + 2285109 * (57/32:ℝ)^(N-1) :=
  ⟨(unrestricted_square_cubic N hN).2,unrestricted_square_diagonal N⟩

end Langton
