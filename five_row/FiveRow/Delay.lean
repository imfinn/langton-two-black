import FiveRow.MaskIdentity
import FiveRow.ListJoin
import FiveRow.LayoutOrders
import FiveRow.Bridge
import FiveRow.Examples

namespace FiveRow

theorem board_size {n : ℕ} (hn : 2 ≤ n) : (initialMasks n).length = width n := by
  by_cases h : n < 4
  · interval_cases n <;> decide
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
  rw [Nat.add_comm 4 t, ← layout_masks, List.length_map, layout_width]

private theorem large_run (h : InterfaceRules) (t : ℕ) :
    ColumnRun (rectRegion (layout t).length) (↑(halfWidth (t+4) + 2*(t+4)+3)) 4
      (colMask ((layout t).map Prod.fst)) (halfWidth (t+4)) 1 (time (t+4)) := by
  have start := centralHead t
  have first : ∃ u us, records (em 0 (t+4)) = u::us ∧ u.input = 1 := by
    cases hh : records (em 0 (t+4)) with
    | nil => simp [hh] at start
    | cons u us => exact ⟨u, us, rfl, by simpa [hh] using start⟩
  have last (p : List Tx) (v : Tx) (hv : records (terminal t) = p ++ [v]) : v.input = 4 := by
    simpa [hv, List.getLast?_append] using terminal_last_digit t
  have run := listJoin (h.westSegment t) (eastSplit t ▸ h.eastSegment t)
    h.leftWall h.rightWall (h.initial t) first last (westOrders t) (beforeOrders t)
    (terminalOrder t) (afterOrders t)
  dsimp only at run
  rw [← eastSplit t] at run
  change ColumnRun (rectRegion (layout t).length) _ 4
    (colMask ((layout t).map Prod.fst)) _ 1 (2*visits (layout t)-1) at run
  rw [layout_time, Nat.add_sub_cancel, westHalf_width, before_length] at run
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc] using run

theorem firstExit_of_interfaces (h : InterfaceRules) (n : ℕ) (hn : 2 ≤ n) :
    Cell.FirstExitAt (Cell.start n) (time n) (↑(halfWidth n + 2*n+3)) 5 .north := by
  by_cases small : n = 2 ∨ n = 3
  · exact Cell.first_exit_small small
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
  rw [ht, Nat.add_comm 4 t]
  have run := large_run h t
  rw [layout_masks, layout_width, ← board_size (by omega : 2 ≤ t+4)] at run
  exact Cell.first_exit_of_columnRun run (initialMasks_bound _) (by decide)

end FiveRow
