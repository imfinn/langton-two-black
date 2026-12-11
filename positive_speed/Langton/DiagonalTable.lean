import Langton.DiagonalWord

/-!
# Certificates on diagonal sign words

Read a finite run backwards, starting with the direction at its end.
Each state records a prefix of the signs read so far, starting with the
current sign. The row's continuation on a prepended sign gives either a
shorter prefix to retain, or a forbidden first return. This allows the
head term of a clock to depend on the subsequent moves.
-/
namespace Langton.Diagonal

structure Row where
  word : List Bool
  cost : ℤ
  down : ℕ
  up : ℕ

structure Table where
  num : ℤ
  den : ℤ
  amp : ℤ
  bound : ℤ
  size : ℕ
  get : ℕ → Row

namespace Table
variable (d : Table)

noncomputable def rate := (d.num : ℝ) / d.den

def Price (u v : Bool) (x y : ℤ) : Prop :=
  (if v then d.den else d.num) * (1 + x + (if u == v then d.amp else -d.amp)) ≤
  (if v then d.num else d.den) * y

instance (u v : Bool) (x y : ℤ) : Decidable (d.Price u v x y) := by
  unfold Price; infer_instance

/-- For an odd hint the indicated prefix has a forbidden return.
For an even hint the indicated row handles the prepended sign. -/
def edge (w : List Bool) (y : ℤ) (u v : Bool) (hint : ℕ) : Bool :=
  let j := hint / 2
  if hint % 2 == 1 then illegal ((u::w).take j)
  else decide (j < d.size) &&
    (((u::w).take (d.get j).word.length) == (d.get j).word) &&
    decide (d.Price u v (d.get j).cost y)

def check (i : ℕ) : Bool :=
  let r := d.get i
  match r.word with
  | [] => false
  | v :: _ =>
    decide (-d.bound ≤ r.cost ∧ r.cost ≤ d.bound) &&
    d.edge r.word r.cost false v r.down &&
    d.edge r.word r.cost true v r.up

def header : Bool :=
  decide (0 < d.den ∧ 3*d.den ≤ 2*d.num ∧ 0 ≤ d.amp ∧ 0 ≤ d.bound ∧ 1 < d.size) &&
    ((d.get 0).word == [false]) && ((d.get 1).word == [true])

def Valid : Prop := d.header = true ∧ ∀ i < d.size, d.check i = true

def block (start n : ℕ) := (List.range n).all fun j => d.check (start+j)

theorem block_sound {start n i : ℕ} (h : d.block start n) (lo : start ≤ i)
    (hi : i < start+n) : d.check i = true := by
  have a := List.all_eq_true.mp h (i-start) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le lo] using a

end Table
end Langton.Diagonal
