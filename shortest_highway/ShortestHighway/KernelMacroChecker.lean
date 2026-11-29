import ShortestHighway.KernelMacroExec
import ShortestHighway.KernelGeometryBridge
import ShortestHighway.KernelSATEndpoints

namespace Highway.Census.KernelMacro
open KernelContact

theorem verified_row {i tree} (ok : verifyRow i tree=true) :
    Data.catalog.Row (ShapeRep tile) 13 i := by
  apply verified_row_of_tables _ _ ok
  · intro j hj
    change (preferredWord j).Valid
    rw [preferredWord_eq]
    exact rawAtlas_valid j (by exact hj)
  · intro j accept
    change decide (908452≤j ∧ j<1114046)=true at accept
    obtain ⟨lo,hi⟩ := of_decide_eq_true accept
    change endsOkay (preferredWord j).word = true
    rw [preferredWord_eq]
    exact Highway.KernelCensus.atlas_terminal_safe j lo hi

end Highway.Census.KernelMacro
