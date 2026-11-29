import ShortestHighway.KernelGeometry.Level4
import ShortestHighway.KernelGeometryRaw.Atlas

namespace Highway.Census.KernelMacro

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
/-- The standalone lookup and the semantically verified atlas encode exactly
the same tree, including every packed numerical field. -/
theorem rawAtlas_eq : RawGeometry.level4 = Geometry.level4 := by rfl

theorem rawAtlas_valid : RawGeometry.level4.Valid :=
  rawAtlas_eq.symm ▸ Geometry.level4_ok

end Highway.Census.KernelMacro
