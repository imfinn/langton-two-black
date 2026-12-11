import Langton.BoardUpperWalk

/-!
Words of complete horizontal excursions in a strip of height five.
A letter gives the entry and return ports, in that order. Consecutive
right excursions leave one complete left excursion between them.
-/

namespace Langton.BoardUpper.Sharp

abbrev Letter := Port × Port
abbrev Word := List Letter

/-- One call at a column, or its continuation from a child. The list
records the complete calls at the next column in chronological order. -/
inductive Single (p : Bool) : Mask → Port → Bool → Port → Mask → Word → Prop
  | ret {m x f z}
      (hx : oddPort x = p) (hz : oddPort z ≠ p)
      (ha : adjacent m x z f) (hd : dep m x z f = false) :
      Single p m x f z (toggle m x z) []
  | advance {m x f y u z n v}
      (hx : oddPort x = p) (hy : oddPort y ≠ p) (hu : oddPort u = p)
      (ha : adjacent m x y f) (hd : dep m x y f = true)
      (rest : Single p (toggle m x y) u false z n v) :
      Single p m x f z n ((y,u) :: v)

/-- Process a string of successive calls, retaining the mask across calls. -/
inductive Feed (p : Bool) : Mask → Word → Mask → Word → Prop
  | nil {m} : Feed p m [] m []
  | cons {m x z n v w k u}
      (head : Single p m x true z n v) (tail : Feed p n w k u) :
      Feed p m ((x,z) :: w) k (v ++ u)

/-- In the opposite orientation, the calls run from one return to the
next entry. -/
def shift : Word → Word
  | [] => []
  | [_] => []
  | a :: b :: w => (a.2,b.1) :: shift (b :: w)

end Langton.BoardUpper.Sharp
