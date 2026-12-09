# A 36-word test for Langton’s ant

**A ten-turn window of an actual ant is absent from the standard highway exactly when it contains one of the 36 words below.** The whole marker must fit inside the window. For example, any ten consecutive turns containing `01010` pass this test for a defect, regardless of the starting board or heading.

At time $t$ the ant reads its current square, turns, flips the square and moves one step. In the words below `0` means white and a right turn, and `1` means black and a left turn. The first digit is the earliest read. The reference word $W$ is the literal 104-turn [standardWord](Langton/MarkersWord.lean), repeated cyclically. All 104 starting phases count, including windows crossing the end of the word.

The literal uses the phase of `LangtonsAnt.certifiedColor`. The shortest-highway project’s [fourteen-cell reference](../shortest_highway/ShortestHighway/PhysicalScope.lean) starts at phase 102 of this word. Phase 29 here therefore corresponds to phase 31 of that reference. The correspondence between the two projects was checked by comparing the 104 letters directly. They use different Lean toolchains.

A **defect** is a starting time whose ten turns are absent from every phase of $W$. Starts one step apart count separately. Several markers inside one window still give just one defect at that start.

## The dictionary

A word is *physical* if an ordinary ant can read it on some finite black seed. A marker is a physical word of length at most ten absent from $W$ whose every shorter contiguous subword occurs in $W$. Lean checks both directions of this characterization. There are no shorter markers than `01010`.

| Length | Count | Markers |
| --- | ---: | --- |
| 5 | 1 | `01010` |
| 6 | 4 | `010011` `101001` `110111` `111011` |
| 7 | 7 | `0100101` `1001001` `1001101` `1010111` `1100100` `1110010` `1110101` |
| 8 | 13 | `00110011` `00110101` `01011010` `01100110` `10010111` `10011001` `10101101` `10110010` `10110100` `10111101` `11011001` `11011011` `11100111` |
| 9 | 9 | `000101101` `001000010` `001011000` `001101101` `100101100` `101000011` `101011001` `101101100` `110000101` |
| 10 | 2 | `0100001001` `1100001000` |

Of the 1,024 binary ten-letter words, **448** are physical. Exactly **84** of those occur in $W$, leaving **364** distinct defect words. These are counts of word types. On any one orbit, defects occur arbitrarily late if and only if at least one fixed marker occurs arbitrarily late. This equivalence alone leaves open whether such an orbit exists from a finite seed.

## What three black squares can do

The [2,752-turn word](Langton/MarkersWord.lean) contains all 36 markers, each with a verified occurrence wholly inside one copy. Its 2,752 cyclic starting positions produce **1,324 defects of 302 distinct types**. To count every start in $q$ full copies of a finite episode, the proof requires the next nine turns as well. Those nine turns complete the windows crossing the final boundary.

The [three-square construction](Langton/WaveFamily.lean) supplies that extra length. For any requested number $n$, one seed realizes at least $n$ occurrences of **each** marker and subsequently runs on the standard highway forever. The seed can depend on $n$. This distinction matters because no single seed with infinitely many defects follows from the construction.

## Exact lifetime counts on three boards

Start at the origin facing north, with positive $y$ pointing north. Every unlisted square is white.

| Initially black squares | Total defect starts over all time | Verified standard tail from time |
| --- | ---: | ---: |
| None | 4,542 | 15,000 |
| `(7, 7)` | 56,163 | 120,000 |
| `(-36, -11)`, `(-2, -58)` | 146,154 | 280,000 |

The last column gives convenient times for certifying the tail. The [record_phases theorem](Langton/MarkersRecords.lean) gives the respective phases 8, 95 and 11 at those times. The first permanent highway turn may be earlier. The one- and two-square examples give lower bounds on the corresponding maxima over all placements. A proof of global optimality would also have to cover every other placement.

The [replay](Langton/MarkersReplay.lean) starts from the specified ink and computes every read. At the cutoff the [tail checker](Langton/MarkersTail.lean) verifies 104 standard turns inside a half-plane. The head returns with the same heading, displaced by two squares along each axis. After shifting coordinates, the two boards agree throughout that half-plane. Moving the half-plane by the displacement keeps it inside itself, so induction repeats the check forever. The first nine verified tail turns also complete the windows that start just before the cutoff.

## Proof map and verification

All names below are in `Langton.Markers` unless a different namespace is shown.

| Result | Lean source |
| --- | --- |
| A repeated visit must alternate colors. The checker constructs a finite seed for every accepted word and covers every window on any board. | [physical_iff and physical_of_read](Langton/MarkersPhysical.lean) |
| Exhaustive census and exact dictionary | [ten_counts](Langton/MarkersEnumeration.lean), [dictionary_size](Langton/MarkersCensus.lean), [dictionary_minimal and short_criterion](Langton/MarkersMinimal.lean) |
| Local and recurrent defects | [marker_criterion and recurring_defect_iff](Langton/Markers.lean) |
| Explicit offsets and counts for copies of the wave | [all_markers_of_wave and marker_multiplicity](Langton/MarkersWave.lean), [wave_positions, wave_types and wave_defects](Langton/MarkersCounts.lean) |
| Three-square orbits realizing the wave | [Langton.threeBlack_all_markers](Langton/WaveFamily.lean), [Langton.threeBlack_defects and Langton.threeBlack_unbounded_defects](Langton/WaveCounts.lean) |
| Complete set of defect times for each specified seed | [ExactlyDefects and Records.verify_sound](Langton/MarkersReplay.lean), [record_witnesses](Langton/MarkersRecords.lean) |

The dictionary, word counts, recurrence equivalence and conditional wave counts use only Lean’s standard axioms. The kernel checks the finite enumerations, including the [bitset representation](Langton/MarkersBitset.lean) and [individual blocks](Langton/MarkersBlocks.lean). The numerical lifetime examples use one `native_decide` for the three finite certificates together. The three-square construction uses a separate [native certificate](Langton/WaveWitness.lean). These concrete orbit results additionally trust `Lean.ofReduceBool`. The general replay and tail arguments require no native check.

With the project's pinned Lean 4.19.0 toolchain and mathlib dependencies installed, run these commands from `positive_speed`.

```sh
lake build Langton.MarkersMinimal Langton.MarkersCounts Langton.MarkersRecords Langton.WaveCounts
lake env lean --stdin <<'LEAN'
import Langton.MarkersMinimal
import Langton.MarkersCounts
import Langton.MarkersRecords
import Langton.WaveCounts
open Langton.Markers
#print axioms dictionary_minimal
#print axioms ten_counts
#print axioms recurring_defect_iff
#print axioms wave_types
#print axioms wave_defects
#print axioms Records.verify_sound
#print axioms record_witnesses
#print axioms Langton.threeBlack_all_markers
#print axioms Langton.threeBlack_defects
LEAN
```
