import ShortestHighway.KernelContactPeriod
import ShortestHighway.KernelContactBatch
import ShortestHighway.KernelForest

namespace Highway.Census.KernelContact
open Crossing

/-- Rows valid through the full budget also prove every smaller prefix,
even when the suffix of the catalog has no local row proofs. -/
theorem Catalog.coverage_before {Key} {t : Catalog Key} {limit : Nat} (maximum : limit ≤ 13)
    {Rep : Key → Board → Prop} {root : Key} (start : t.Member 0 root)
    (blank : Rep root (fun _ => false))
    (shift : ∀ {g B y}, Rep g B → y%2=0 → Rep g (rowShift y B))
    (rows : ∀ i, i<t.count → t.rank i<limit → t.Row Rep 13 i) : CoverageTo limit := by
  apply coverage_of_nodes maximum Rep t.Member ⟨root,start,blank⟩ (fun _ real even => shift real even)
  intro k g hk mem
  obtain ⟨i,hi,hr,rfl⟩ := mem
  have row := rows _ hi (by omega)
  constructor
  · intro B len active rep short inside outside
    obtain ⟨child,⟨j,hj,hjr,eq⟩,repr⟩ := row.returns (by omega) rep short inside outside
    exact ⟨child,⟨j,hj,by omega,eq⟩,repr⟩
  · exact row.terminal

open KernelMacro

/-- A standalone certificate can use a smaller lookup table for just those
entries referenced by its trees. All lookups needed for its bound are checked. -/
theorem forest_coverage {s : Forest} {K : Nat} (maximum : K≤13)
    (start : s.catalog.Member 0 [])
    (valid : ∀ i<s.wordCount, (s.word i).Valid)
    (terminal : ∀ i, s.terminal i=true → endsOkay (s.word i).word=true)
    (rows : ∀ i, i<s.catalog.count → s.catalog.rank i<K → ∃ tree,
      checkTree s (s.catalog.rank i+1) 13 tree 0 (s.catalog.key i) [] = true) :
    CoverageTo K := by
  apply s.catalog.coverage_before (Rep:=ShapeRep s.tile) maximum start
    ⟨[],rfl,(by simp),rfl⟩ shapeRep_shift
  intro i bound rank
  obtain ⟨tree,pass⟩ := rows i bound rank
  apply node_of_complete
  have h := checkTree_sound s valid terminal pass
  intro ps keys allowed
  have effect := h ps (keys ▸ List.Perm.refl _) (fun p hp => ⟨(allowed p hp).1,by simp⟩)
  have zero : pixel 0 = fun _ => false := funext fun p => pixel_zero p
  simpa only [zero] using effect

end Highway.Census.KernelContact
