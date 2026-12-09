import Langton.DiscoveryGraph

/-! A second, independent finite certificate. Charge a unit when a diagonal
can set a new record on the fourth read in a thirteen-read window.
The preceding ports of every old site must lie below the new level. -/
namespace Langton.Discovery.Deficit

abbrev Normal := Bool × Bool

def normals : List Normal := [(false,false),(false,true),(true,false),(true,true)]

def level (f : Normal) (p : Point) : ℤ :=
  (if f.1 then -p.1 else p.1) + (if f.2 then -p.2 else p.2)

def lowPort (v : List Visit) (f : Normal) (r : ℤ) (z : Visit) (d : Dir) : Bool :=
  decide (level f (z.pos - vec d) < r ∧
    level f (z.pos + vec (turn (!z.label.2) d)) < r) && port v z d

def lowAt (v : List Visit) (f : Normal) (r : ℤ) (i : ℕ) : Bool :=
  let z := v[i]!
  z.label.1 == .first || (List.range i).any (fun j => v[j]!.pos == z.pos) ||
    (decide (level f z.pos < r) &&
      (lowPort v f r z z.dir || lowPort v f r z (reverseDir z.dir)))

def possible (v : List Visit) (f : Normal) : Bool :=
  let r := level f v[3]!.pos
  (List.range 3).all (fun i => decide (level f v[i]!.pos < r)) &&
    (List.range 13).all (lowAt v f r)

def charge (w : List Label) : Bool :=
  [Dir.east, Dir.north, Dir.west, Dir.south].any fun d =>
    let v := geometry 0 d w
    normals.any (possible v)

def plain : List Label := [(.old,false), (.old,true), (.first,false)]

/-- Only prefixes already passing the port test are expanded. -/
def extend : ℕ → List Label → List (List Label)
  | 0, w => [w]
  | k+1, w => plain.flatMap fun a =>
    let u := w ++ [a]
    if allowed false u then extend k u else []

structure Edge where
  src : List Label
  dst : List Label
  gain : ℤ

def edge (w : List Label) : Edge :=
  ⟨w.take 12, w.drop 1, (if w[12]!.1 == .first then 2 else -2) +
    if charge w then 1 else 0⟩

def edges : List Edge := (extend 13 []).map edge

abbrev Cost := Std.HashMap (List Label) ℤ

def price (t : Cost) (w : List Label) : ℤ :=
  min 10 (max 0 (t.getD w 0))

private def relax : ℕ → Cost → Cost
  | 0, t => t
  | k+1, t => Id.run do
    let mut m := t
    let mut changed := false
    for e in edges do
      let q := e.gain + m.getD e.dst 0
      if m.getD e.src 0 < q then
        changed := true
        m := m.insert e.src q
    if changed then return relax k m
    return m

def prices : Cost := relax 24 ∅

def checks (t : Cost) : Bool :=
  edges.all fun e => decide (e.gain + price t e.dst ≤ price t e.src)

end Langton.Discovery.Deficit
