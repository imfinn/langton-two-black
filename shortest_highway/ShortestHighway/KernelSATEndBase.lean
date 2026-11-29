import ShortestHighway.KernelSAT
import ShortestHighway.KernelMacroTable

namespace Highway.KernelCensus
open Census.KernelMacro

def firstTerminalID := 908452

/-- Local certificate for the packed word column. The initial partial page may
    also contain return words below the first terminal ID. -/
def WordPageGood (base n width packed : Nat) : Prop :=
  ∀ j<n, firstTerminalID ≤ base+j → Census.goodPrefix (field packed width j) = true

def checkWordPage (base n width packed : Nat) (ix : Index) : Bool :=
  (List.range n).all fun j => base+j < firstTerminalID || ix.contains (field packed width j)

theorem certifyWordPage {base n width packed ix} (safe : Safe ix)
    (ok : checkWordPage base n width packed ix = true) : WordPageGood base n width packed := by
  intro j hj lo
  have h := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h
  exact safe _ (h.resolve_left (Nat.not_lt_of_ge lo))

/-- Ordered geometry tables share exactly the checked word fields. -/
def GeometrySafe (a : Atlas) (base : Nat) : Prop :=
  ∀ j<a.size, firstTerminalID ≤ base+j → Census.goodPrefix (a.at j).word = true

theorem pageSafe {p : AtlasPage} {base n} (h : WordPageGood base n p.wordWidth p.words) :
    GeometrySafe (.page p n) base := h

theorem joinSafe {l r : Atlas} {base} (left : GeometrySafe l base)
    (right : GeometrySafe r (base+l.size)) :
    GeometrySafe (.join l.size l r) base := by
  intro i hi hlo
  by_cases lt : i < l.size
  · simpa only [Atlas.at,lt,ite_true] using left i lt hlo
  · simp only [Atlas.size] at hi
    simpa only [Atlas.at,lt,ite_false] using right (i-l.size) (by omega) (by omega)

theorem belowSafe {a : Atlas} {base} (h : base+a.size ≤ firstTerminalID) :
    GeometrySafe a base := by intro i hi lo; omega

end Highway.KernelCensus
