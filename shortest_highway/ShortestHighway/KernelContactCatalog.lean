import ShortestHighway.KernelContact

namespace Highway.Census.KernelContact

/-- Shape identifiers are 21-bit digits. A leading one terminates a serialized
key. Twelve admissions can leave at most twelve independent preceding groups.
Only the decoded key is used in any logical claim about a physical board. -/
def groupIds : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, code =>
    if code ≤ 1 then [] else code%2097152 :: groupIds fuel (code >>> 21)

/-- Fixed-width random access inside one literal page. The on-disk format
can choose its width separately for every page. -/
structure KeyPage where
  width : Nat
  data : Nat

def KeyPage.get (page : KeyPage) (offset : Nat) : List Nat :=
  groupIds 12 ((page.data >>> (page.width*offset)) % (2^page.width))

end Highway.Census.KernelContact
