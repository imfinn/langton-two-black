import Mathlib

namespace FiveRow

/-- Number of columns on either side of the starting cut. -/
def halfWidth (n : ℕ) := n^2 + 3*n + 3

def width (n : ℕ) := 2 * halfWidth n

/-- Claimed first-exit time, measured in individual turn–flip–move updates. -/
def time (n : ℕ) := (112*n^3 + 240*n^2 + 536*n + 381) / 3

/-- Five-bit masks in physical west-to-east order. Bit zero is the bottom row. -/
def initialMasks (n : ℕ) : List ℕ :=
  let left := [13,11,22] ++ ((List.range (n-1)).reverse.flatMap fun t =>
    let k := t+2
    (List.replicate k [17,7]).flatten ++ (if k > 2 then [8,22] else [8,18])) ++ [17,7,9,22]
  let right := [30,10,30,11,30] ++ ((List.range (n-1)).reverse.flatMap fun t =>
    let k := t+1
    (List.replicate k [14,24]).flatten ++ (if k > 1 then [10,30,11,30] else [10,30,8,24,13,26]))
  left.reverse ++ right

private theorem modThree (n : ℕ) : (112*n^3 + 240*n^2 + 536*n + 381) % 3 = 0 := by
  have step (k : ℕ) : 112*(k+1)^3 + 240*(k+1)^2 + 536*(k+1) + 381 =
      (112*k^3 + 240*k^2 + 536*k + 381) + (112*k^2 + 272*k + 296)*3 := by ring
  induction n with
  | zero => decide
  | succ k ih => rw [step]; simpa using ih

theorem three_time (n : ℕ) : 3 * time n = 112*n^3 + 240*n^2 + 536*n + 381 := by
  have h := Nat.mod_add_div (112*n^3 + 240*n^2 + 536*n + 381) 3
  rw [modThree, Nat.zero_add] at h
  exact h

theorem width_bounds (n : ℕ) (hn : 2 ≤ n) : n^2 ≤ width n ∧ width n ≤ 8*n^2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  dsimp [width, halfWidth]
  constructor <;> nlinarith [Nat.zero_le (k^2)]

theorem time_lower (n : ℕ) : 32*n^3 ≤ time n := by
  have h := three_time n
  omega

/-- An integer formulation of the lower bound T ≥ N^(3/2), avoiding real rounding. -/
theorem time_squared_ge_width_cubed (n : ℕ) (hn : 2 ≤ n) :
    width n ^ 3 ≤ time n ^ 2 := by
  calc
    width n^3 ≤ (8*n^2)^3 := Nat.pow_le_pow_left (width_bounds n hn).2 _
    _ ≤ (32*n^3)^2 := by ring_nf; omega
    _ ≤ time n^2 := Nat.pow_le_pow_left (time_lower n) _

/-- Along arbitrarily large exhibited widths the ratio T/N exceeds any chosen constant. -/
theorem exceeds_linear (C lower : ℕ) :
    ∃ n, 2 ≤ n ∧ lower ≤ width n ∧ C * width n < time n := by
  let n := C + lower + 2
  have hn : 2 ≤ n := by dsimp [n]; omega
  obtain ⟨hlo, hhi⟩ := width_bounds n hn
  refine ⟨n, hn, ?_, ?_⟩
  · dsimp [n] at *; nlinarith [Nat.le_mul_self (C+lower+2)]
  · have hC : C + 1 ≤ n := by dsimp [n]; omega
    have hmul := Nat.mul_le_mul_right (8*n^2) hC
    have hl := time_lower n
    have hn2 : 0 < n^2 := pow_pos (by omega : 0 < n) _
    nlinarith [Nat.mul_le_mul_left C hhi]
end FiveRow
