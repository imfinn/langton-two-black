import Langton.Core

/-!
A finite certificate for the first-colour imbalance. Each label records the
read bit and whether this read is new, a return, or the first return to the
initial head. The last case has no physical predecessor at its earlier read.
-/

namespace Langton.Discovery

inductive Kind where
  | first | old | rootReturn
  deriving DecidableEq, Hashable, Inhabited, Repr

abbrev Label := Kind × Bool

def alphabet : List Label :=
  [(.first, false), (.first, true), (.old, false), (.old, true),
   (.rootReturn, false), (.rootReturn, true)]

def signed (a : Label) : ℤ :=
  if a.1 == .first then (if a.2 then -1 else 1) else 0

def reverseDir : Dir → Dir
  | .east => .west
  | .west => .east
  | .north => .south
  | .south => .north

structure Visit where
  pos : Point
  dir : Dir
  label : Label

instance : Inhabited Visit := ⟨⟨0, .east, default⟩⟩

def geometry (p : Point) (d : Dir) : List Label → List Visit
  | [] => []
  | a :: tail =>
    let e := turn a.2 d
    ⟨p, d, a⟩ :: geometry (p + vec e) e tail

/-- A predecessor or successor read by the time of entry cannot be marked
fresh later in the window. The first position of the window is exempt. -/
def available (v : List Visit) (p : Point) : Bool :=
  v.tail.all (fun z => !(z.label.1 == .first && z.pos == p))

def port (v : List Visit) (z : Visit) (d : Dir) : Bool :=
  (z.label.1 == .rootReturn || available v (z.pos - vec d)) &&
    available v (z.pos + vec (turn (!z.label.2) d))

/-- Adjacent visits at a repeated site have opposite colours. A locally
first old visit needs two possible neighbours of its earlier visit. -/
def allowedAt (rooted : Bool) (v : List Visit) (i : ℕ) : Bool :=
  let z := v[i]!
  let same := fun j => v[j]!.pos == z.pos
  let prior := (List.range i).reverse.find? same
  match prior with
  | some j => z.label.1 != .first && v[j]!.label.2 != z.label.2
  | none => z.label.1 == .first ||
      (!rooted && (port v z z.dir || port v z (reverseDir z.dir)))

def allowed (rooted : Bool) (w : List Label) : Bool :=
  [Dir.east, Dir.north, Dir.west, Dir.south].any fun d =>
    let v := geometry 0 d w
    (List.range w.length).all (allowedAt rooted v)

/-- Keep the last nine labels and a flag for the unique root return. -/
abbrev Context := Bool × List Label

def admits (s : Context) (a : Label) : Bool :=
  !(s.1 && a.1 == .rootReturn) && allowed (s.2.length < 9) (s.2 ++ [a])

def advance (s : Context) (a : Label) : Context :=
  (s.1 || a.1 == .rootReturn, (s.2 ++ [a]).drop (s.2.length + 1 - 9))

abbrev Bound := ℤ × ℤ
abbrev Table := Std.HashMap Context Bound

def score (p : Bound) (a : Label) : Bound :=
  (p.1 + 2 * signed a - 1, p.2 - 2 * signed a - 1)

/-- Certificate verification checks every admissible extension, including
the short startup lengths, without relying on the table generation method. -/
def verifies (t : Table) : Bool :=
  (t[((false, []) : Context)]? == some ((0, 0) : Bound)) &&
  t.toList.all fun (s, p) =>
    decide (p.1 ≤ 7 ∧ p.2 ≤ 7) &&
    alphabet.all fun a =>
      !(admits s a) ||
      match t[advance s a]? with
      | none => false
      | some q => decide ((score p a).1 ≤ q.1 ∧ (score p a).2 ≤ q.2)

/-- Propagate upper bounds on both signed excesses. Only changed states
require another pass. The iteration count affects search, never soundness. -/
private def saturate : ℕ → Table → List Context → Table
  | 0, t, _ => t
  | _+1, t, [] => t
  | k+1, t, work => Id.run do
    let mut m := t
    let mut todo := []
    for s in work do
      let p := m.getD s (0, 0)
      for a in alphabet do
        if admits s a then
          let d := advance s a
          let q := score p a
          match m[d]? with
          | none =>
            m := m.insert d q
            todo := d :: todo
          | some old =>
            if old.1 < q.1 || old.2 < q.2 then
              m := m.insert d (max old.1 q.1, max old.2 q.2)
              todo := d :: todo
    return saturate k m todo

def potential : Table :=
  saturate 50 ((∅ : Table).insert (false, []) (0, 0)) [(false, [])]

end Langton.Discovery
