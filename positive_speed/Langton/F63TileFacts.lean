import Langton.F63Pieces

namespace Langton.F63.Traffic

theorem tile_of_range {c : State} {x : ℤ} {n i t : ℕ}
    (lo : x + ↑(i*n) ≤ (run c t).pos.1)
    (hi : (run c t).pos.1 < x + ↑(i*n) + n) : tileAt c x n t = i := by
  have pos : 0 < n := by omega
  unfold tileAt
  apply le_antisymm
  · have lt : ((run c t).pos.1-x).toNat / n < i+1 := by
      rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
      omega
    omega
  · rw [Nat.le_div_iff_mul_le pos]
    omega

theorem WholeAt.tile {c : State} {x y : ℤ} {W n s t : ℕ}
    (p : WholeAt c x y W n s) (lo : s ≤ t) (hi : t < s + 2*n) :
    tileAt c x n t = tileAt c x n s := by
  obtain ⟨_,b,pair,_⟩ := p
  let j := if b then (t-s)/2 else n-1-(t-s)/2
  have hj : j < n := by unfold j; split <;> omega
  have which : t = slotDate n s b j ∨ t = slotDate n s b j + 1 := by
    unfold slotDate j
    cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> omega
  have hit : (run c t).pos.1 = x + ↑(tileAt c x n s * n) + j := by
    rcases (pair j hj).sites with ⟨l,r⟩|⟨l,r⟩ <;>
      rcases which with h|h <;> rw [h] <;> first | exact congrArg Prod.fst l | exact congrArg Prod.fst r
  exact tile_of_range (by omega) (by omega)

end Langton.F63.Traffic
