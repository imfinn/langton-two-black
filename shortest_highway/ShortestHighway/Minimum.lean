import ShortestHighway.Equality

namespace Highway

/-- Existence of a nonzero translating motion of the given duration in the
    ordinary square-grid ant with finite initial black support. -/
def Attainable (P : Nat) : Prop :=
  ∃ s o v, FinitePaint s ∧ Translates s o P v

/-- The period spectrum has least element 104; every witness at the minimum
    agrees from its own nominated onset with one rigidly placed phase. -/
def ShortestHighwayTheorem : Prop :=
  Attainable 104 ∧ (∀ P, Attainable P → 104 ≤ P) ∧
  ∀ (s : State) (o : Nat) (v : Pos), FinitePaint s → Translates s o 104 v → StandardFrom s o

theorem minimum_of_prefix_coverage (checked : Census.PrefixCoverage) : ShortestHighwayTheorem := by
  obtain ⟨_,lower⟩ := Census.shortest_of_prefix_coverage checked
  refine ⟨⟨standardSeed,0,(2,2),standardSeed_finite,standardSeed_translates⟩,?_,?_⟩
  · rintro P ⟨s,o,v,finite,tr⟩
    exact (lower s o P v finite tr).1
  · intro s o v finite tr
    exact standard_at_given_onset tr ((lower s o 104 v finite tr).2 rfl)

end Highway
