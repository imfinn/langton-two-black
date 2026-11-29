import ShortestHighway.KernelSATLookup

namespace Highway.KernelCensus

/-- Count the word entries in the searchable index. -/
def Index.size : Index → Nat
  | .leaf ws => ws.length
  | .fork _ l r => l.size + r.size

/-- A lookup in the generated index rules out every competing translating period
    tested by the finite proof. -/
theorem terminal_lookup_excludes {w : Nat} (found : terminalIndex.contains w = true) :
    Census.endsOkay w = true := by
  simp [Census.endsOkay, terminalIndex_safe _ found]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem terminal_index_size : terminalIndex.size = 205594 := by decide +kernel

end Highway.KernelCensus
