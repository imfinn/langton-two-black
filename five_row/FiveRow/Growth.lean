import FiveRow.Padding

namespace FiveRow

private theorem width_strict (n : ℕ) : width n < width (n+1) := by
  dsimp [width, halfWidth]
  nlinarith

private theorem width_double (n : ℕ) (hn : 2 ≤ n) : width (n+1) ≤ 2 * width n := by
  dsimp [width, halfWidth]
  nlinarith [Nat.zero_le (n^2)]

private theorem bracket (N : ℕ) (h : 26 ≤ N) :
    ∃ n, 2 ≤ n ∧ width n ≤ N ∧ N < width (n+1) := by
  induction N, h using Nat.le_induction with
  | base => exact ⟨2, by decide, by decide, by decide⟩
  | succ k _ ih =>
    obtain ⟨n, hn, low, high⟩ := ih
    by_cases mid : width (n+1) ≤ k+1
    · refine ⟨n+1, by omega, mid, ?_⟩
      have := width_strict (n+1)
      omega
    · exact ⟨n, hn, by omega, by omega⟩

/-- For every width from 26 onward, an explicitly right-padded board attains at
least N√N/4 cell updates before its first exit, which occurs through its top edge. -/
theorem all_widths_from_family
    (family : ∀ n, 2 ≤ n → Cell.FirstExitAt (Cell.start n) (time n)
      (↑(halfWidth n + 2*n + 3)) 5 .north)
    (size : ∀ n, 2 ≤ n → (initialMasks n).length = width n)
    (N : ℕ) (hN : 26 ≤ N) :
    ∃ (s : Cell.State) (t : ℕ) (x : ℤ), s.masks.length = N ∧
      Cell.FirstExitAt s t x 5 .north ∧ (N : ℝ) * Real.sqrt N / 4 ≤ t := by
  obtain ⟨n, hn, low, high⟩ := bracket N hN
  let extra := List.replicate (N - width n) 0
  let s := Cell.pad (Cell.start n) extra
  refine ⟨s, time n, ↑(halfWidth n + 2*n + 3), ?_, (family n hn).pad_right (by decide) extra, ?_⟩
  · simp only [s, extra, Cell.pad, Cell.start, List.length_append, List.length_replicate, size n hn]
    omega
  · have nw : N ≤ 2 * width n := high.le.trans (width_double n hn)
    have cube : N^3 ≤ 8 * (time n)^2 := calc
      N^3 ≤ (2 * width n)^3 := Nat.pow_le_pow_left nw _
      _ = 8 * (width n)^3 := by ring
      _ ≤ 8 * (time n)^2 := Nat.mul_le_mul_left _ (time_squared_ge_width_cubed n hn)
    have hc : (N : ℝ)^3 ≤ 8 * (time n : ℝ)^2 := by exact_mod_cast cube
    have hs : ((N : ℝ) * Real.sqrt N)^2 ≤ (4 * (time n : ℝ))^2 := calc
      _ = (N : ℝ)^3 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ 8 * (time n : ℝ)^2 := hc
      _ ≤ _ := by nlinarith [sq_nonneg (time n : ℝ)]
    have := le_of_sq_le_sq hs (by positivity)
    linarith

end FiveRow
