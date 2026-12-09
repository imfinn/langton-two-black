# A long detour from three black cells

For any requested number of repetitions, a seed with exactly three black
cells produces a long run of a primitive 2,752-turn word and then settles
onto the standard 104-step highway. **The seed varies with the request.**
The theorem gives no example of a finite seed that avoids the highway
forever.

## Reproduce the family

Choose an integer $j \ge 0$. Translate these three points by $(-20j,-20j)$.

$$
\{(-399,-372),\ (-600,-579),\ (-200,-217)\}.
$$

Everything else starts white. The ant starts at the origin facing north.
Read the colour **before** each turn, starting at time zero. White means
turn right and black means turn left. Flip the square, then move forward.
The positive axes point east and north.

| Event | Time or duration |
| --- | ---: |
| First read of the wave, at $(-13,-50)$ facing west | $a=167037+4160j$ |
| Wave length | $L=22603+2752j$ |
| First read after the wave | $a+L=189640+6912j$ |
| Certified permanent highway from this time onward | $T=229376+6912j$ |

The reads on $[a,a+L)$ are $j+8$ complete blocks followed by 587 letters.
Each full block displaces the ant by $(-20,-20)$ and restores its heading.
Neither neighbouring read continues this phase of the wave. Every smaller
positive shift fails within the first 27 comparisons. From $T$ onward the
read sequence is the standard word in phase 29, with position advancing by
$(2,-2)$ and heading restored every 104 steps. This is a sufficient time
for the permanent highway. The proof does not minimize $T$.

## What grows

A defect is a ten-turn word absent from all cyclic phases of the standard
word. Count overlapping occurrences separately. Among the starts
$a \le t < a+2752(j+8)$ there are **exactly $1324(j+8)$ defects**. The
spare 587 letters supply the nine turns needed across the final boundary.
The first full block alone exhibits **302 distinct defect words**. All
36 minimal markers in the [dictionary](Langton/MarkersCensus.lean) occur
at least $j+8$ times each on this same orbit. These counts establish
unboundedness with three cells. They do not establish an upper bound for
seeds with fewer cells.

There is also a finite-board consequence. The initial marks lie in the
integer square $[-640-20j,36]^2$, of side $N=677+20j$. Its first exit
time $t$ exists and satisfies

$$
t \ge 189640+6912j, \qquad 5t+221656 \ge 1728N.
$$

This compares different squares and different initial seeds.

## How the proof works

The base replay cuts the plane at $x+y=-200$ and $x+y=-240$. At each
crossing it records position, heading and the phase of a passive observer
that checks the wave. The two ordered lists of 185 crossings agree after
translation by $(-20,-20)$. The strip between the cuts starts blank.

| Region | Moves before the wave | Moves during the wave |
| --- | ---: | ---: |
| Starting region | 44,878 | 9,707 |
| Blank strip | 4,160 | 2,752 |
| Terminal region | 117,999 | 10,144 |

Lean proves that matching lists compose into an ordinary trajectory,
including all repeated crossings. Inserting another blank strip translates
the terminal region with its three marks and leaves the starting region
fixed. Induction gives the two time formulas. After the last wave read,
the terminal region supplies a further 39,736 steps and a 104-step cycle.
A board comparison on a region invariant under forward translation lets
Lean repeat that cycle forever.

## Build and trust

From `positive_speed`, run `lake build Langton.WaveCounts`. All public
theorems below are in the `Langton` namespace.

| Lean source | Main result |
| --- | --- |
| [WaveCut](Langton/WaveCut.lean), [WaveReplay](Langton/WaveReplay.lean) | Composition of local histories and soundness of the finite checker |
| [WaveTail](Langton/WaveTail.lean) | Transfer from one checked cycle to an infinite standard tail |
| [WaveWitness](Langton/WaveWitness.lean), [WaveAssembly](Langton/WaveAssembly.lean) | Crossing data, finite replay and the terminal region guarantee |
| [WaveFamily](Langton/WaveFamily.lean) | `threeBlack_wave`, `threeBlack_maximal`, `threeBlack_exit_bound`, `threeBlack_all_markers` |
| [WavePrimitive](Langton/WavePrimitive.lean), [WaveMotion](Langton/WaveMotion.lean) | `wave_primitive` and `threeBlack_motion` |
| [WaveCounts](Langton/WaveCounts.lean) | `threeBlack_defects`, `threeBlack_defect_types`, `threeBlack_unbounded_defects` |

The generic proofs, word primitivity and block displacements use only
standard Lean axioms. One finite check, `Langton.Wave.certificate_ok`,
uses `native_decide` for the three replays and the highway continuation.
The orbit theorems therefore also depend on `Lean.ofReduceBool`, which
requires trust in native evaluation. The witness data are included in the
source. No external simulator or trace file is needed to build the proof.
