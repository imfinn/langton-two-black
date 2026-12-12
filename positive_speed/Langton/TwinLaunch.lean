import Langton.TwinBlocks

/-! Entry into a seven-row tile. The westbound sweep prepares the right arm,
then turns around at the boundary between the two arms. -/
namespace Langton.TwinTile

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem start : Pass (M ++ V) 4 5 .west 30 (Z ++ C) (-1) 4 .west 0 := by
  apply sound
  decide +kernel

theorem shift : Pass (M ++ Z) 1 4 .west 20 (Z ++ X) (-1) 4 .west 8 := by
  apply sound
  decide +kernel

private theorem turn : Pass (L ++ G ++ Z) 4 4 .west 70 (G ++ D ++ X) 5 1 .east 0 := by
  apply sound
  decide +kernel

private theorem sweep (k : ℕ) :
    Pass (rep M k ++ Z) (2*(k:ℤ)-1) 4 .west (20*k) (Z ++ rep X k) (-1) 4 .west 0 := by
  induction k with
  | zero => simpa using idle Z (-1) 4 .west
  | succ k ih =>
    have h := (shift.padL (rep M k)).join (ih.padR X)
      (by simp [List.append_assoc]) (by simp; omega)
    exact h.shape (by rw [rep_last]; simp [List.append_assoc]) (by simp; omega)
      (by omega) (by rw [rep_last]; simp [List.append_assoc]) rfl (by omega)

private theorem rightSweep (k : ℕ) :
    Pass (rep M (k+1) ++ V) (2*(k:ℤ)+4) 5 .west (20*k+30)
      (Z ++ rep X k ++ C) (-1) 4 .west 0 := by
  have h := (start.padL (rep M k)).join ((sweep k).padR C)
    (by simp [List.append_assoc]) (by simp; omega)
  exact h.shape (by rw [rep_last]; simp [List.append_assoc]) (by simp; omega)
    (by omega) rfl rfl (by omega)

theorem launch (n : ℕ) (hn : 1 ≤ n) :
    Pass (rep L (n+1) ++ G ++ rep M n ++ V) (4*(n:ℤ)+7) 5 .west (20*n+80)
      (mid 0 n) (2*(n:ℤ)+5) 1 .east 0 := by
  cases n with
  | zero => omega
  | succ k =>
    have h := ((rightSweep k).padL (rep L (k+1) ++ L ++ G)).join
      ((turn.padR (rep X k ++ C)).padL (rep L (k+1)))
      (by simp [List.append_assoc]) (by simp; omega)
    exact h.shape (by rw [rep_last L (k+1)]; simp [List.append_assoc]) (by simp; omega)
      (by omega) (by rw [mid, rep_succ X]; simp [List.append_assoc]) (by simp; omega) (by omega)

end Langton.TwinTile
