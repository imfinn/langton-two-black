import ShortestHighway.Minimum
import ShortestHighway.Census.Exhausted

namespace Highway

/-- Among finite-paint translating tails, the least period is 104.
At that period the motion matches a standard highway phase from the stated onset. -/
theorem standard_highway_is_shortest : ShortestHighwayTheorem :=
  minimum_of_prefix_coverage Census.coverage_unconditional

/-- The bound holds for every supplied translating period, including
nonprimitive periods and periods that start after a finite transient. -/
theorem translating_period_ge_104 {s : State} {o P : Nat} {v : Pos}
    (finite : FinitePaint s) (tr : Translates s o P v) : 104 ≤ P :=
  standard_highway_is_shortest.2.1 P ⟨s, o, v, finite, tr⟩

/-- At equality the nominated onset already follows a phase of the standard
motion, with one fixed proper rotation and one fixed spatial translation. -/
theorem standard_from_of_period_104 {s : State} {o : Nat} {v : Pos}
    (finite : FinitePaint s) (tr : Translates s o 104 v) : StandardFrom s o :=
  standard_highway_is_shortest.2.2 s o v finite tr

end Highway
