import ShortestHighway.KernelForest
import ShortestHighway.KernelShapeData.TileLookup
import ShortestHighway.KernelContactData.Catalog
import ShortestHighway.KernelHotWords

namespace Highway.Census.KernelMacro
open KernelContact

def dataForest : Forest :=
  ⟨ShapeData.compact,Data.catalog,preferredWord,1114046,
    fun i => decide (908452≤i ∧ i<1114046)⟩

def tile := dataForest.tile

/-- One row checks the full branch tree from its empty concrete inlet paint. -/
def verifyRow (i : Nat) (tree : MacroNode) : Bool :=
  checkTree dataForest (Data.catalog.rank i + 1) 13 tree 0 (Data.catalog.key i) []

/-- The individual shape rows depend only on the validity of the independent
geometry and terminal lookup catalogs. -/
theorem verified_row_of_tables
    (valid : ∀ i<dataForest.wordCount, (dataForest.word i).Valid)
    (terminal : ∀ i, dataForest.terminal i=true → endsOkay (dataForest.word i).word=true)
    {i tree} (ok : verifyRow i tree=true) : Data.catalog.Row (ShapeRep tile) 13 i := by
  apply node_of_complete
  have h := checkTree_sound dataForest valid terminal ok
  intro ps keys allowed
  have effect := h ps (keys ▸ List.Perm.refl _) (fun p hp => ⟨(allowed p hp).1,by simp⟩)
  have empty : pixel 0 = fun _ => false := by funext p; exact pixel_zero p
  change Effect tile (Data.catalog.Member (Data.catalog.rank i+1)) (Data.catalog.rank i+1 < 13) (layout tile (pixel 0) ps) at effect
  rwa [empty] at effect

end Highway.Census.KernelMacro
