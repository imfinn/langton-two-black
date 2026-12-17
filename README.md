# Langton’s ant in Lean

**[All 18 illustrated guides](https://imfinn.github.io/langton-ant/) · [By scope](https://imfinn.github.io/langton-ant/#scope) · [By topic](https://imfinn.github.io/langton-ant/#topics) · [Project hub](https://github.com/imfinn/langton-ant) · [Four-rank proof guide](positive_speed/K4.md) · [Board proof guide](positive_speed/GROWTH.md)**

This repository began with two black cells. It now holds the Lean projects, proof certificates and interactive examples for the full collection. Each project retains its own toolchain. The two-cell proof and paper follow the index below.

## Result index

The main results either reframe the translation question or give sharp answers. To compare hypotheses directly, [browse by scope](https://imfinn.github.io/langton-ant/#scope). The [four paint theorems](https://imfinn.github.io/langton-ant/#recordings) allow any initial board and recording length.

### Main results

| Illustrated guide | Result | Proof |
|---|---|---|
| [Positive speed and translation](https://imfinn.github.io/langton-ant/positive-speed/) | Positive upper escape speed is equivalent to eventual translation for finite seeds. | [Source](positive_speed/Langton/Escape.lean) |
| [B92 · Deeper nests and renewal grids](https://imfinn.github.io/langton-ant/paint-grids/) | For any fixed path length and nesting depth, uncovered calls, disjoint paths and disjoint patterns give a linear bound. The patterns can mix aligned nests and renewal grids. | [Source](positive_speed/Langton/B92.lean) |
| [Two black cells, anywhere](https://imfinn.github.io/langton-ant/two-black/) | At most two black cells always give the exact 104-step highway. | [Source](exact_two_black) |
| [The shortest highway](https://imfinn.github.io/langton-ant/shortest-highway/) | The minimum translating period from a finite seed is 104. Equality forces the standard highway up to phase and orientation. | [Source](shortest_highway) |
| [Five rows and the limit ½](https://imfinn.github.io/langton-ant/five-row-quadratic/) | The maximum first-exit time is N²/2 + Θ(N). | [Source](positive_speed/Langton/FiveConstant.lean) |

### Further advances

| Illustrated guide | Result | Proof |
|---|---|---|
| [Rational velocity](https://imfinn.github.io/langton-ant/velocity/) | Every finite seed has a rational limiting average velocity. | [Source](positive_speed/Langton/Velocity/Bridge.lean) |
| [Seven-row strips and the 5/16 lower bound](https://imfinn.github.io/langton-ant/square-stacks/) | For every N ≥ 26, some start lasts at least 5(N − 8)³/16 moves. The family’s normalized time tends to 5/16. | [Source](positive_speed/Langton/PackedLimit.lean) |
| [First exit from a square](https://imfinn.github.io/langton-ant/square-cubic/) | Five-row layers give cubic delays for both first exit and highway onset. The general first-exit upper bound is exponential with base (3 + √17)/4. | [Source](positive_speed/Langton/SquareCritical.lean) |
| [F63 · How long does paint last?](https://imfinn.github.io/langton-ant/paint-lifetimes/) | Enough low-paint observations force a crossing chain. A finite seed that never translates would need [arbitrarily late chains](https://imfinn.github.io/langton-ant/paint-lifetimes/#nontranslation) of every length. | [Source](positive_speed/Langton/F63Observable.lean) |
| [B91 · Crossings and nested pairs](https://imfinn.github.io/langton-ant/paint-pairs/) | At any fixed path length, uncovered calls, disjoint paths and aligned nested pairs give a linear bound on the recording length. | [Source](positive_speed/Langton/B91Max.lean) |
| [K4 · Five lifetimes, four arrows](https://imfinn.github.io/langton-ant/four-ranks/) | At four arrows, aligned nests suffice in place of B92’s grid alternative. A fixed cap on live marks in every row and column also removes the nests. | [Source](positive_speed/Langton/K4.lean) |

### Tools and examples

| Illustrated guide | Result | Proof |
|---|---|---|
| [Crossing square annuli](https://imfinn.github.io/langton-ant/annuli/) | A nontranslating finite seed must take superlinear time to cross doubling annuli. | [Source](positive_speed/VELOCITY.md) |
| [Three cells, a long detour](https://imfinn.github.io/langton-ant/three-black/) | Three cells can force arbitrarily many temporary repeats of a primitive 2,752-turn word. | [Source](positive_speed/WAVE.md) |
| [Discovering new squares](https://imfinn.github.io/langton-ant/discovery/) | A square-root deficit bounds discovery on a fixed finite seed. | [Source](positive_speed/DISCOVERY.md) |
| [C72 · Thirty moves on two rows](https://imfinn.github.io/langton-ant/two-rows/) | An explicit inequality bounds visits using width, entries and disjoint crossing paths. | [Source](positive_speed/Langton/F63C72.lean) |
| [Diagonal strip widths](https://imfinn.github.io/langton-ant/strips/) | For finite seeds, confinement to some strip along a chosen diagonal is equivalent to eventual translation along it. The blank run needs half-width 41. | [Source](positive_speed/STRIPS.md) |
| [A 36-word test](https://imfinn.github.io/langton-ant/markers/) | 36 markers detect every nonstandard physical ten-turn window. | [Source](positive_speed/MARKERS.md) |
| [The first five-row example](https://imfinn.github.io/langton-ant/five-row-delay/) | The earlier Ω(N√N) construction answers Etse’s fixed-height question. | [Source](five_row) |

## Reproduce the results

| What to check | Instructions |
|---|---|
| Paint lifetimes and two-row traffic | [Observation and traffic theorems](positive_speed/F63.md) · [Audit](positive_speed/F63Audit.txt) · Run `cd positive_speed && ./check-paint.sh` for the whole suite |
| Pairs, renewal grids and the four-rank theorem | [Pairs](positive_speed/B91.md) · [Grids](positive_speed/B92.md) · [Four ranks](positive_speed/K4.md) · [Kernel replay](positive_speed/K4Replay.txt) |
| Reflected strips, diagonal visits and crossing counts | [Proof guide](positive_speed/PACKED.md) · [Audit](positive_speed/PackedAudit.txt) · Run `cd positive_speed && ./check-packed.sh` |
| Neighboring columns and the equal-color counterexample | [Columns](positive_speed/PAIRS.md) · [Pairs of reads](positive_speed/TWINS.md) · Run `cd positive_speed && ./check-pairs.sh && ./check-twins.sh` |
| Exact five-row limit and square upper bounds | [Proof and certificate guide](positive_speed/GROWTH.md) · [Axiom audit](positive_speed/GrowthAudit.txt) · Run `cd positive_speed && ./check-growth.sh` |
| Five-row construction, square cubic delays, velocity, annuli and strips | [Setup and audits](positive_speed/BOARDS.md) · Run `cd positive_speed && ./check-extensions.sh` |
| Shortest highway | [Kernel certificates](shortest_highway/README.md) |
| Escape speed, discovery, detours and markers | [Positive speed](positive_speed/README.md) · [Extended suite](positive_speed/DECEMBER.md) |
| Original five-row delay | [Five-row project](five_row/README.md) |
| Two black cells | [Exact highway identification](exact_two_black/README.md) · [Reproduce the original recurrence](REPRODUCIBILITY.md) |

The paint, board, strip and velocity audits use only Lean’s standard axioms. The two-cell and three-cell constructions use additional native computation. Consult each project’s audit for the exact dependencies.

---

# Two black cells. Anywhere.

**A computer-assisted proof for classical Langton's ant, checked with Lean.**

> **Every start with at most two black cells eventually follows the standard 104-step highway.**
>
> Start with an otherwise white, infinite square grid. Place the black cells anywhere, and put the ant at any position, facing any direction. Eventually, its directions and the colors it encounters repeat every 104 steps. With each repetition, the ant advances **two rows and two columns along one of the four diagonals**.
>
> **There is no bound on how far apart the cells may be.**

```lean
open TwoBlack in
theorem TwoBlack.exact_standard_highway (s : State) (h : AtMostTwoBlack s) :
  ∃ o, PermanentP104 (run o s) ∧ ExactStandardFrom s o
```

[Read the paper](paper/TWO_BLACK_CELLS_REVISED.md) · [How the proof works](docs/PLAIN_ENGLISH.md) · [Research context](docs/LITERATURE_REVIEW.md) · [Shortest-highway page](https://imfinn.github.io/langton-two-black/shortest-highway/) · [Positive-speed page](https://imfinn.github.io/langton-two-black/positive-speed/)

![Three Langton-ant simulations beginning with two black cells at different positions, followed by close-ups of their translating highway cycles.](docs/assets/two-black.gif)

*Three starting arrangements, three journeys into diagonal repetition. Teal outlines mark the initial black cells; the teal arrow follows the ant. The animation jumps ahead between scenes. [Static preview](docs/assets/two-black.png) · [About the animation](docs/ANIMATION.md).*

## The rule

On a white cell, turn right. On a black cell, turn left. Flip the cell's color, then move forward one square. These two rules can produce a long, complicated journey before the repeating diagonal motion begins. “Two black cells” describes the initial board; the ant keeps painting cells as it moves.

## Why two cells matter

By the time the ant reaches the second black cell, it may have painted a large area and traveled far from its starting point. The second cell can then alter a journey already in progress. A proof has to account for that history and for every possible distance between the initial cells.

[Hao Ke's earlier theorem](ACKNOWLEDGEMENTS.md) established the unrestricted one-black-cell case. This result extends the guarantee to two cells. The broader question—whether every finite initial pattern eventually produces a repeating diagonal highway—remains open. The [research context](docs/LITERATURE_REVIEW.md) explains how this result fits into earlier work.

## The ideas behind the proof

**Extend a corridor.** Parts of the ant's journey follow a repeating highway between regions it has already painted. The proof shows how to lengthen such a corridor by one 104-step block and account for the extra steps on each crossing. Repeating that argument covers corridors of arbitrary length, including return trips and pairs of interacting corridors.

**Cover every second-cell encounter.** The second cell can affect the ant near its earlier trail, along a corridor, or farther along a highway. The proof groups these possibilities into families, each covering many placements, and shows that the families cover every placement that can change the walk. It also handles cells the ant never visits.

**Make the repetition permanent.** Once a repeating segment is found, the proof checks that the cells ahead give the same turns on the next segment. A geometric argument shows why that agreement continues with every repetition, however far the ant travels.

The corridor arguments and the complete treatment of the second cell are the central ideas behind this extension. The [plain-English explanation](docs/PLAIN_ENGLISH.md) develops them step by step.

## The repeating pattern

The repeating pattern describes the ant's movement, facing direction, and the colors it encounters. Its painted trail can keep growing, with earlier debris left behind. The two-cell recurrence supplies an onset for 104-step translation. Lean now connects it to the minimum-period classification. At that very onset the ant follows a cyclic phase of the standard highway, up to a fixed rotation by a multiple of 90° and spatial translation, and its least positive translating period is 104. The combined proof inherits the compiled checks used to establish recurrence.

[Illustrated turn sequence](https://imfinn.github.io/langton-two-black/shortest-highway/#two-black) · [Combined Lean theorem](exact_two_black/ExactTwoBlack.lean) · [Build instructions](exact_two_black/) · [Combined axiom audit](exact_two_black/Audit.txt)

## The shortest translating period

A companion formalization proves that **104 is the least translating period over all finite initial black patterns**, with arbitrary initial ant position and heading. At period 104 the ant follows the standard highway from the stated onset, up to phase, rotation by a multiple of 90°, and translation. Lean 4.36.0's kernel checked the census and the full theorem. The axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`.

[Illustrated companion page](https://imfinn.github.io/langton-two-black/shortest-highway/) · [Theorem and reproduction instructions](shortest_highway/README.md) · [Axiom audit](shortest_highway/Audit.txt) · [Generated certificate download](https://github.com/imfinn/langton-two-black/releases/tag/shortest-highway-v0.1.0)

## Positive escape speed and eventual translation

For each finite seed, three conditions are equivalent. The trajectory eventually translates, the ant has positive upper escape speed, and there is a seed-dependent constant **A** such that the ant reaches arbitrarily large radii **R** within **A × R** steps. Here radius means maximum coordinate displacement from the starting square. Lean checks both equivalences using only `propext`, `Classical.choice`, and `Quot.sound`.

[Illustrated companion page](https://imfinn.github.io/langton-two-black/positive-speed/) · [Lean project and reproduction](positive_speed/README.md) · [Equivalence theorems](positive_speed/Langton/Escape.lean) · [Axiom audit](positive_speed/CHECKED.txt)

## Escape, discovery and three-cell detours

A finite seed that never translates has maximum displacement by time $t$ at most $(1/2+o(1))t/\log\log t$. Lean also gives an explicit finite crossing test for translation and a bound on the least period at a prescribed positive speed. These results use only the standard axioms.

For a fixed finite seed, the first $n$ reads visit at most $n/2-\sqrt n/4+O(1)$ distinct squares. A different construction shows how long a three-cell seed can depart from standard behaviour. Move the same triangle farther from the ant and **all 36 minimal forbidden words** can each occur as many times as requested before the ant settles onto the standard highway. The discovery bounds and the three-cell construction use compiled finite checks.

[December proof guide](positive_speed/DECEMBER.md) · [Discovery bounds](positive_speed/DISCOVERY.md) · [Marker dictionary](positive_speed/MARKERS.md) · [Three-cell family](positive_speed/WAVE.md) · [Axiom audit](positive_speed/DecemberAudit.txt)

## The five-row delay

Five rows suffice to keep Langton’s ant inside a rectangle for a superlinear number of updates. For every width **N ≥ 26**, an explicit colouring and starting pose give at least **[1103 / (41√41)] × N√N** updates before the first exit. This coefficient, approximately 4.201455, is attained by padding the 26-column board to width 41. This answers Kossi Roland Etse’s question about linear escape bounds at fixed height.

[Illustrated guide and interactive board replay](https://imfinn.github.io/langton-two-black/five-row-delay/) · [Lean theorems](five_row/FiveRow/Result.lean) · [Axiom audit](five_row/Audit.txt) · [Build instructions and checker](five_row/)

## Check the two-black-cell proof

The proof combines mathematical arguments about infinitely many placements with calculations that check a finite collection of cases. Lean checks the mathematical arguments, and the calculations run as compiled Lean programs. Those calculations rely on Lean's compiler and runtime. The [verification report](AUDIT.md) and [technical trust explanation](TRUST.md) give the full details.

To check the result yourself, install [elan](https://github.com/leanprover/elan), Python 3, and a working C compiler, then run:

```sh
git clone https://github.com/imfinn/langton-two-black.git
cd langton-two-black
elan toolchain install leanprover/lean4:v4.30.0
bash ./scripts/validate.sh --clean
```

This builds the proof, prints its logical assumptions, and runs tests that deliberately corrupt the check data to confirm that the checkers reject those changes. The recorded clean build took about 91 minutes; build time varies by machine.

The original two-black-cell recurrence proof uses **Lean 4.30.0 with no external Lean packages**. All required proof data are included. [Reproduction instructions](REPRODUCIBILITY.md) also cover data generation, independent simulations, and the manual GitHub Actions validation workflow.

## Read further

| Read | What you will find |
|---|---|
| [Paper](paper/TWO_BLACK_CELLS_REVISED.md) | The revised manuscript, incorporating the audit and literature review |
| [How the proof works](docs/PLAIN_ENGLISH.md) | An accessible explanation of the main ideas |
| [Research context](docs/LITERATURE_REVIEW.md) | Earlier results, the contribution here, and questions still open |
| [Formal proof](lean/TwoBlack/Main.lean) and [proof map](docs/PROOF_MAP.md) | The Lean theorem and the arguments it depends on |
| [Verification report](AUDIT.md) and [trust explanation](TRUST.md) | What was checked and the assumptions needed to accept the result |
| [Manuscript review](docs/MANUSCRIPT_REVIEW.md) | Comparison with the original manuscript and the corrections now incorporated |
| [Reproduction instructions](REPRODUCIBILITY.md) | Build commands, data generators, tests, and recorded evidence |

[Original manuscript](paper/TWO_BLACK_CELLS.md) · [Manuscript revision notes](paper/REVISION_NOTES.md)

[Acknowledgements and references](ACKNOWLEDGEMENTS.md) · [Source provenance and licensing](PROVENANCE.md)
