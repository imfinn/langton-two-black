import Mathlib

namespace FiveRow

/-- Incoming and outgoing horizontal crossings, encoded by the arrival row and heading. -/
structure Tx where
  input : Nat
  output : Option Nat
  deriving DecidableEq, Repr

/-- One vertical step followed, when still in the strip, by one horizontal step.
The low five bits of the mask are the five cells, in order from bottom to top. -/
def move (mask d : Nat) : Nat × Option Nat :=
  let y := d % 5
  let east := decide (d < 5)
  let b := mask.testBit y
  let m := mask ^^^ (1 <<< y)
  let z1 := if east == b then y + 2 else y
  if z1 == 0 || z1 > 5 then (m, none)
  else
    let z := z1 - 1
    let c := m.testBit z
    let east' := if b != c then east else !east
    (m ^^^ (1 <<< z), some (if east' then z else z + 5))

def replay (mask : Nat) : List Nat → Nat × List Tx
  | [] => (mask, [])
  | d :: ds =>
    let o := move mask d
    let r := replay o.1 ds
    (r.1, ⟨d,o.2⟩ :: r.2)

/-- Crossings on one side of this column, in chronological order. -/
def edgeEvent (right : Bool) (t : Tx) : List Nat :=
  (if decide (5 ≤ t.input) == right then [t.input] else []) ++
    (match t.output with
    | none => []
    | some d => if decide (d < 5) == right then [d] else [])

def leftEdge (ts : List Tx) := ts.flatMap (edgeEvent false)
def rightEdge (ts : List Tx) := ts.flatMap (edgeEvent true)

abbrev Col := Nat × List (List Nat × Nat)

def wordPow {α : Type} (w : List α) : Nat → List α
  | 0 => []
  | n+1 => w ++ wordPow w n

def word (col : Col) : List Nat := col.2.flatMap (fun p => wordPow p.1 p.2)
def records (col : Col) : List Tx := (replay col.1 (word col)).2

end FiveRow
