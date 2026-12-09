import Langton.DiscoveryGraph

namespace Langton.Discovery

/-- Single compiled finite check, kept separate from the unbounded argument. -/
theorem potential_verified : verifies potential = true := by native_decide

end Langton.Discovery
