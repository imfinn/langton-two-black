import Langton.Core

/-! The rectangular recurrence common to the clock construction and the
local obstruction. Interior steps have diagonal weight three. -/
namespace Langton.SquareTime

open Finset

def D : ℕ → ℕ → ℤ
  | 0, _ => 1
  | _+1, 0 => 1
  | i+1, j+1 => D (i+1) j + D i (j+1) + 3 * D i j

@[simp] theorem D_zero_left (j : ℕ) : D 0 j = 1 := by rw [D]
@[simp] theorem D_zero_right (i : ℕ) : D i 0 = 1 := by cases i <;> rw [D]

theorem D_succ (i j : ℕ) :
    D (i+1) (j+1) = D (i+1) j + D i (j+1) + 3 * D i j := by rw [D]

theorem D_pos (i j : ℕ) : 0 < D i j := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    induction j with
    | zero => simp
    | succ j hj => rw [D_succ]; linarith [ih j, ih (j+1)]

theorem D_mono {i j k l : ℕ} (h : i ≤ k) (h' : j ≤ l) : D i j ≤ D k l := by
  apply le_trans (b := D k j)
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      cases j with
      | zero => simp
      | succ j => rw [D_succ]; linarith [D_pos k j, D_pos (k+1) j]
  · induction l, h' using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih =>
      cases k with
      | zero => simp
      | succ k => rw [D_succ]; linarith [D_pos k l, D_pos k (l+1)]

theorem D_sum (m n : ℕ) :
    D m n = 1 + 4 * ∑ i ∈ range m, ∑ j ∈ range n, D i j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step (r : ℕ) : D (m+1) r = D m r + 4 * ∑ j ∈ range r, D m j := by
      induction r with
      | zero => simp
      | succ r hr => rw [D_succ, sum_range_succ]; linarith
    rw [step, sum_range_succ, ih]
    ring

end Langton.SquareTime
