import FiveRow.Assembly
import FiveRow.Delay
import FiveRow.Growth

namespace FiveRow

/-- The explicit five-row board has its first exit on the stated cell update,
at the northern boundary, for every n ≥ 2. -/
theorem five_row_first_exit (n : ℕ) (hn : 2 ≤ n) :
    Cell.FirstExitAt (Cell.start n) (time n) (↑(halfWidth n + 2*n + 3)) 5 .north :=
  firstExit_of_interfaces verifiedInterfaces n hn

/-- The exit time is the minimum over the full orbit of the single-step map. -/
theorem first_exit_time_is_least (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {k : ℕ | (Cell.step^[k] (Cell.start n)).inside = false} (time n) :=
  (five_row_first_exit n hn).isLeast

/-- A five-row witness at every width N ≥ 26, with an explicit Ω constant. -/
theorem five_row_lower_bound (N : ℕ) (hN : 26 ≤ N) :
    ∃ (s : Cell.State) (t : ℕ) (x : ℤ), s.masks.length = N ∧
      Cell.FirstExitAt s t x 5 .north ∧ (N : ℝ) * Real.sqrt N / 4 ≤ t :=
  all_widths_from_family five_row_first_exit (fun _ h => board_size h) N hN

/-- A sharpened uniform constant for the same five-row boards and right-padding rule. -/
theorem five_row_padded_lower_bound (N : ℕ) (hN : 26 ≤ N) :
    ∃ (s : Cell.State) (t : ℕ) (x : ℤ), s.masks.length = N ∧
      Cell.FirstExitAt s t x 5 .north ∧
      (1103 / (41 * Real.sqrt 41)) * (N : ℝ) * Real.sqrt N ≤ t :=
  padded_lower_bound_from_family five_row_first_exit (fun _ h => board_size h) N hN

/-- At width 41 the padded witness itself attains this coefficient exactly. -/
theorem padded_ratio_at_41 :
    let s := Cell.pad (Cell.start 2) (List.replicate 15 0)
    s.masks.length = 41 ∧ Cell.FirstExitAt s 1103 20 5 .north ∧
      (1103 / (41 * Real.sqrt 41)) * (41 : ℝ) * Real.sqrt 41 = 1103 := by
  refine ⟨by decide, Cell.first_exit_2.pad_right (by decide) _, ?_⟩
  have h : Real.sqrt 41 ≠ 0 := by positivity
  field_simp
  ring

/-- Arbitrarily large valid boards beat each real linear coefficient. -/
theorem five_row_superlinear (C : ℝ) (lower : ℕ) :
    ∃ (s : Cell.State) (t : ℕ) (x : ℤ), lower ≤ s.masks.length ∧
      (∀ m ∈ s.masks, m < 32) ∧ Cell.FirstExitAt s t x 5 .north ∧
      C * s.masks.length < t := by
  obtain ⟨K, hK⟩ := exists_nat_gt C
  obtain ⟨n, hn, large, delay⟩ := exceeds_linear K lower
  refine ⟨Cell.start n, time n, _, ?_, initialMasks_bound n, five_row_first_exit n hn, ?_⟩
  · simpa [Cell.start, board_size hn] using large
  · change C * ((initialMasks n).length : ℝ) < (time n : ℝ)
    rw [board_size hn]
    calc
      C * (width n : ℝ) ≤ (K : ℝ) * (width n : ℝ) := mul_le_mul_of_nonneg_right hK.le (by positivity)
      _ < (time n : ℝ) := by exact_mod_cast delay

end FiveRow
