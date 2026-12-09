import Langton.MarkersWord

/-!
A small distinguishing prefix suffices to rule out *every* nonzero
cyclic shift of the 2752-word. The computation here is kernel-reduced.
-/

namespace Langton

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem distinguish_check :
    ((List.range 2751).all fun k =>
      (List.range 27).any fun i => waveBit i != waveBit (k+1+i)) = true := by
  decide +kernel

theorem wave_primitive {p : ℕ} (hp : 0 < p) (h : p < 2752) :
    ∃ i < 27, waveBit i ≠ waveBit (p+i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have ok := List.all_eq_true.mp distinguish_check k (List.mem_range.mpr (by omega))
  simpa using ok

end Langton
