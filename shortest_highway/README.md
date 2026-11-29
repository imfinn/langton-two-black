# The least translating period of Langton’s ant

**Lean 4.36.0’s kernel verified that the least finite-seed translating period is 104 and that every period-104 trajectory is the standard highway up to rotation, translation and phase.** The complete theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. The two corollaries `Highway.translating_period_ge_104` and `Highway.standard_from_of_period_104` state the lower bound and equality case separately. [Theorem source](HighwayCertificate.lean) · [Actual theorem and axiom output](Audit.txt) · [Literature and novelty](LITERATURE.md)

The claim concerns the ordinary two-colour ant on the infinite square lattice. It turns right on white, left on black, toggles the cell and advances one unit. Initially only finitely many cells are black. The initial head position and heading are arbitrary.

A positive integer P is a **translating period** when, from some finite time onward, advancing P ticks always adds the same nonzero vector to the head position and restores its heading. The vector need not be primitive. The board can accumulate a wake. The statement quantifies over all finite initial paint, all onset times, all positive periods and all nonzero translation vectors. It concerns trajectories that eventually translate. Whether every finite seed eventually translates is a separate open question.

## The mathematical statement

1. An explicit 14-black-cell seed translates by (2, 2) every 104 ticks forever. Its read word is phase 102 of the reference word separately certified for the ant on the initially blank plane.
2. Every translating period of every finite seed is at least 104.
3. At period 104 the entire sequence of positions and headings **from the stated onset** agrees with a single phase of the standard highway after a fixed proper quarter-turn rotation and a fixed spatial translation. The phase is an element of `Fin 104`. Arbitrary paint outside the head’s path makes uniqueness of the initial board a different claim.

[State, dynamics and translation](ShortestHighway/Basic.lean) · [Formal statement](ShortestHighway/Minimum.lean) · [Equality from the stated onset](ShortestHighway/Equality.lean) · [Blank-board identification](ShortestHighway/PhysicalScope.lean)

Finiteness matters. On an infinite checkerboard, a north-facing head started on white moves alternately east and north, giving translation by (1, 1) every two ticks. This example also has a Lean proof. Conversely, if only positions are required to repeat up to translation, consecutive positions determine the heading after one further tick. The period lower bound therefore covers that convention as well. [Checkerboard example](ShortestHighway/Checkerboard.lean) · [Position-only reduction](ShortestHighway/PhysicalScope.lean)

## Why the search can be finite

**Choose a boundary far ahead of the seed.** Suppose a translator has P ≤ 104. Parity and the previously established unit-diagonal obstruction let us orient it so its largest displacement coordinate is an eastward advance d ≥ 2. Each period contains P/2 horizontal steps, of which P/4 + d/2 are eastward. An east step in one period contributes one crossing to a fixed residue class of vertical boundaries modulo d. Averaging over the d classes gives at most P/(4d) + 1/2 ≤ 13.5 eastward entries per boundary. One class has at most 13. This is the counting intuition. Lean proves the required finite-window form by contradiction. If every remote boundary needed fourteen entries to reach depth 104 beyond it, the crossing count would give P ≥ 54d ≥ 108. It therefore obtains a previously untouched boundary, beyond the transient, where depth 104 is reached using at most 13 entries. [Unit displacement](ShortestHighway/Unit.lean) · [Counting](ShortestHighway/Speed.lean) · [Remote-boundary witness](ShortestHighway/ShortWitness.lean)

**Stop each entry after 104 ticks.** Some entry reaches depth 104, so its first 104 ticks stay inside the half-plane. Every earlier returning excursion lasts less than P. Otherwise, exactly P ticks before its first exit it would already have been farther outside, contradicting first exit. The deep entry therefore supplies 104 consecutive reads preceded by at most 12 returning excursions of length less than 104. A quarter-turn and translation put that final entry at the origin facing east. Normalization allows every possible even difference between entry rows. [Short excursions](ShortestHighway/ShortCalls.lean) · [Trace construction](ShortestHighway/ShortTrace.lean) · [Normalized trace](ShortestHighway/CenteredTrace.lean)

**Cover all possible histories.** Start with the empty right half-plane. After each returning excursion, a list of shapes describes the paint, with an unknown even vertical offset for each shape. Overlaps toggle modulo two. The certificate proposes a motion segment and enough contacts to cover every placement that could change a read. Lean checks that coverage, the paint and head position at exit, and the full key of each successor. Induction from the empty configuration then covers all thirteen admissions, including all actual histories that the abstraction represents. The census has 1,986,469 distinct boundary states. [Induction on admissions](ShortestHighway/KernelContact.lean) · [Contact and return checker](ShortestHighway/KernelForest.lean) · [Certificate format](kernel_cert/README.md)

**Check the colours read.** The certificate uses 478,122 distinct words for returning or 104-step segments. Lean verifies their motion by joining shorter segments, with 10,464 distinct base segments of at most eight steps. Among these words, 205,594 are 104-step terminal words. For every potentially eligible period, the terminal proof uses overlap, displacement and first-visit colour constraints. Far enough ahead of the seed, a cell first reads white and alternates on successive visits. A realizable word at period 104 must match a cyclic phase of the standard word. The physical argument promotes this agreement to the entire trajectory from the stated onset. [Segment semantics](ShortestHighway/KernelMacro.lean) · [Certified joins](ShortestHighway/KernelMacroTable.lean) · [Terminal proof](ShortestHighway/KernelSAT.lean) · [Physical implication](ShortestHighway/Census/Goal.lean)

This argument specializes the portfolio’s half-plane approach to **short translating periods**. Its conclusion does not depend on the portfolio’s stronger proposed bounds on the speed of all trajectories. The project also contains implications from such bounds with their hypotheses displayed explicitly. [Conditional speed argument](ShortestHighway/Classification.lean)

## Reproducing the proof

The project selects Lean 4.36.0 through elan. Lake fetches the pinned upstream dependency on the first build. The full archive includes the generated proof sources. For the compact source archive, run `python3 kernel_cert/regenerate.py` first. The generator requires Python 3 and a C++17 compiler with a 128-bit integer type. [Regeneration and formats](kernel_cert/README.md)

Run these commands in the project directory. Lake reuses successfully checked modules on later runs. The separate table target is used by the audit.

```sh
lake build HighwayCertificate +ShortestHighway.PhysicalScope:olean +ShortestHighway.SixAdmissions:olean +ShortestHighway.Census.Table:olean +ShortestHighway.Checkerboard:olean
lake env lean Audit.lean
```

Lean's kernel checks each finite batch by reduction. The proof generators supply candidate geometry, successor indices and terminal witnesses. Theorems about the checker transfer the successful checks to all possible real histories. The project’s public minimum theorem, lower bound, equality case and census theorem have the same three logical axioms, `propext`, `Classical.choice`, and `Quot.sound`. The audit also fails if any additional axiom occurs in the dependencies of those four theorems. [Thirteen-admission proof](ShortestHighway/Census/Exhausted.lean) · [Axiom guard](Audit.lean) · [Actual output](Audit.txt)

On the verification machine (10-core Apple silicon, 32 GiB of RAM), the recorded parallel row-check build took 4 hours and 24 minutes. The semantic geometry build took 1 hour and 9 minutes, overlapping the numerical run. These are incremental build measurements with the pinned dependencies available. After building the full theorem, a separate Lean process replayed the public module against its checked imports. To repeat that final replay, run `lake env leanchecker -v HighwayCertificate`. [Actual axiom output](Audit.txt)

## Independent checks

- A standalone eight-admission certificate covers 915 states and proves that every finite-seed translating period is at least 68. It has the same three logical axioms. [Eight-admission theorem](ShortestHighway/KernelContactPartialEight.lean)
- A separate kernel computation excludes all finite-seed translating periods below 52 by bounding the depth attainable with at most six admissions. [Six-admission theorem](ShortestHighway/SixAdmissions.lean)
- The shortened portfolio C++ enumeration produced 36,354 distinct 104-read prefixes. The geometry and periodicity filters yielded 7,571 period–word pairs. Four passed the finite-seed condition, all at P = 104 and at phases 4, 79, 81 and 82 of the same standard word. A separate Lean kernel certificate checks the 7,571 listed inputs. The exact C++ search and the conservative Lean search use different representations and can encounter different numbers of prefixes. [Reproduction and data](short_census/README.md) · [Table proof](ShortestHighway/Census/Table.lean)
- The supplied P36 streaming verifier and its instrumented extrema run were recompiled and replayed against the supplied logs. Both share the core search algorithm. [Portfolio replay](replay_portfolio.py)

## Sources and novelty

The literature report compares the theorem and its individual ingredients with earlier public work. Its search log includes bibliographic records, forward citation lists, repository queries and versioned preprints. [Literature and novelty report](LITERATURE.md) · [Machine-readable search log](literature-search.json)

This project depends on Aether-254’s prior Lean formalization at commit `67bb5d42bb103fb7be3977e04d907cddaca24938`. In particular it reuses the already formalized Ke unit-diagonal obstruction and the finite-paint word criterion. The blank-board identification also uses the earlier certified blank-board trajectory. Lake fetches that pinned repository. [Upstream project](https://github.com/Aether-254/langtonsant/tree/67bb5d42bb103fb7be3977e04d907cddaca24938) · [Lake manifest](lake-manifest.json)
