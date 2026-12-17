import Langton.B92Base
import Langton.K4Growth

namespace Langton.F63.K4

/-- Transverse coordinate. No normalization by a gcd is needed. -/
def normal (v : Point) : Point →+ ℤ where
  toFun z := v.1*z.2 - v.2*z.1
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add]; ring

theorem normal_apply (v z : Point) : normal v z = v.1*z.2 - v.2*z.1 := rfl
@[simp] theorem normal_self (v : Point) : normal v v = 0 := by rw [normal_apply]; ring

theorem normal_inj (v : Point) (vx : 0 < v.1) {a b : Point}
    (col : a.1=b.1) (n : normal v a = normal v b) : a=b := by
  rw [normal_apply,normal_apply,col] at n
  exact Prod.ext col (mul_left_cancel₀ vx.ne' (sub_left_inj.mp n))

theorem normal_lip (v p t : Point) (r : ℕ) (hr : Near p t r) :
    (normal v p - normal v t).natAbs ≤ (v.1.natAbs+v.2.natAbs)*r := by
  rw [← map_sub, normal_apply,add_mul]
  exact (Int.natAbs_sub_le _ _).trans (by
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hr.2) (Nat.mul_le_mul_left _ hr.1))

end Langton.F63.K4
