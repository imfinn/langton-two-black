import Langton.B92Pitch

/-! One layer of the renewal grid. An outer site provides one column
and one row for all copies. A vertical offset by g periods leaves
the column time unchanged and shifts the row time by minus g periods. -/
namespace Langton.F63.B92
open Filter Finset
noncomputable section
open Classical

variable {R k D L m : ℕ} {A : ℕ → Recording R k D L} {x : Film}

namespace Replay.Blocks
variable {M : ℕ} {U : Motion} {h : Replay A x} (B : h.Blocks m M U)


def date (t : Bool → ℤ) (j : Fin m) (c : Bool) :=
  if c then t true else t false + (-B.g j) * U.P

def point (t : Bool → ℤ) (j : Fin m) (c : Bool) :=
  pos x (B.s j) + U.path (B.date t j c)

structure Layer (B : h.Blocks m M U) where
  w : Word
  t : Bool → ℤ
  left : h.role w < B.low
  right : B.high < h.role (w*star)
  terminal : ∀ c, U.Terminal (t c)
  aligned : ∀ j c, axis c (B.point t j c) = axis c (pos x w)
  far : ∀ j c, M < (axis (!c) (B.point t j c) - axis (!c) (pos x w)).natAbs

def site (l : B.Layer) : Option (Fin m × Bool) → Point
  | none => pos x l.w
  | some (j,c) => B.point l.t j c

structure Advances (l r : B.Layer) : Prop where
  outer : h.role r.w < h.role l.w ∧ h.role (l.w*star) < h.role (r.w*star)
  later : ∀ j c d, B.date l.t j c < B.date r.t j d
  move : ∀ i a col, M < (axis col (B.site r a) - axis col (B.site l i)).natAbs ∧
    0 < (axis col (B.site r a) - axis col (B.site l i)) * axis col U.drift

theorem point_true (t : Bool → ℤ) (j : Fin m) :
    B.point t j true = pos x (B.base*tick^(t true)) + (0,B.g j * U.drift.2) := by
  rw [point,B.shift,(B.motion _).1,date,if_pos rfl,add_right_comm]

theorem point_false (t : Bool → ℤ) (j : Fin m) :
    B.point t j false = pos x (B.base*tick^(t false)) + (-B.g j * U.drift.1,0) := by
  rw [point,B.shift,(B.motion _).1,date,if_neg (by decide),(U.translated _ _).1]
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add]
  constructor <;> ring

theorem terminal (l : B.Layer) (j : Fin m) (c : Bool) : U.Terminal (B.date l.t j c) := by
  cases c
  · exact U.shift_terminal _ _ (l.terminal false)
  · exact l.terminal true

end Replay.Blocks
end
end Langton.F63.B92
