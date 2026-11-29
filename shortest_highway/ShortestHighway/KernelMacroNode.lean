import Std

namespace Highway.Census.KernelMacro

/-- An untrusted macro proof tree. An edge records the slot of one unused
shape and its proposed vertical displacement, followed by a subtree.
The verifier checks the physical meaning of every field. -/
inductive MacroNode where
  | mk (word : Nat) (next : Option Nat) (shift : Int) (added : Option Nat)
       (children : List (Nat × Int × MacroNode))
  deriving Inhabited

/-- Chunked random access keeps a kernel shift bounded by one literal page. -/
structure NumberTable where
  width : Nat
  page : Nat → Nat

def NumberTable.get (t : NumberTable) (i : Nat) : Nat :=
  (t.page (i/64) >>> (t.width * (i%64))) % (2^t.width)

/-- Node words have fixed-width scalar fields, followed by the start of an
edge range. Arc words contain a shape slot, signed vertical displacement,
and local child number. Pages can share identical subtrees. -/
structure MacroPage where
  roots : NumberTable
  nodes : NumberTable
  edges : NumberTable

private def signed (n : Nat) : Int :=
  if n%2=0 then (n/2 : Nat) else -(Int.ofNat (n/2) + 1)

private def maybeIndex : Nat → Option Nat
  | 0 => none
  | i+1 => some i

private def decode (page : MacroPage) : Nat → Nat → MacroNode
  | 0, _ => .mk 0 none 0 none []
  | fuel+1, index =>
    let packed := page.nodes.get index
    let word := packed % (2^21)
    let next := maybeIndex ((packed >>> 21) % (2^22))
    let shift := signed ((packed >>> 43) % (2^16))
    let added := maybeIndex ((packed >>> 59) % 16)
    let count := (packed >>> 63) % (2^16)
    let start := packed >>> 79
    let edges := (List.range count).map fun i =>
      let edge := page.edges.get (start+i)
      (edge%16, signed ((edge >>> 4) % (2^16)), decode page fuel (edge >>> 20))
    .mk word next shift added edges

/-- Every branch attaches one of at most twelve previously admitted groups,
so thirteen nested nodes suffice for a faithful input. A malformed source
still yields an ordinary finite tree subject to the full local check. -/
def MacroPage.tree (page : MacroPage) (offset : Nat) : MacroNode :=
  decode page 13 (page.roots.get offset)

end Highway.Census.KernelMacro
