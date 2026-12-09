# Escape, discovery and long detours in Langton’s ant

**A finite seed that never translates must escape slowly.** Write $M(t)$ for the greatest distance the ant has reached from its starting square by time $t$, using the larger of the two absolute coordinate differences. For every $\varepsilon>0$ and all sufficiently large $t$,

$$
M(t)\log\log t \le (1/2+\varepsilon)t.
$$

The [Lean theorem](Langton/IngressEscape.lean) applies to every finite initial pattern, position and heading, conditional on the absence of an eventual translating tail. A translating tail repeats the sequence of reads, headings and displacements with a nonzero net shift. The paint behind the ant can keep changing. All logarithms here are natural.

Three further results describe how many squares an ant can visit and how long it can depart from standard behaviour.

| Question | Result |
| --- | --- |
| [How many different squares can the ant read?](DISCOVERY.md) | With $K$ black squares initially, the first $n$ reads cover at most $\lfloor(n+7)/2\rfloor+2K$ sites. There is an equality example for every $K$. For fixed $K$ the count is at most $n/2-\sqrt n/4+(169K+231)/4$. |
| [Which ten turns could belong to the highway?](MARKERS.md) | Of 448 physically possible ten-turn words, 84 occur on the standard highway. The remaining 364 are precisely the ones containing at least one of 36 minimal forbidden words. |
| [Can a sparse seed repeat all 36 markers?](WAVE.md) | For every $N$, one three-cell seed exhibits each marker at least $N$ times before taking the standard highway. Moving a fixed triangle farther away supplies the family. |

Exactly 4,542, 56,163 and 146,154 departures occur over the entire lifetimes of [three specified boards](Langton/MarkersRecords.lean) with zero, one and two black cells. The global maxima over all one- and two-cell placements are **unproved here**. The construction establishes that three cells suffice for unbounded counts across seeds. Whether three is the minimum requires an upper bound for every seed with at most two cells. Eventual translation of each individual seed alone cannot supply that uniform bound.

## A finite test for translation

Choose a direction, say east. At time zero the whole half-plane strictly east of the head must be white. The other side can contain arbitrary paint. Define

$$
C(j)=2^{2(j+4)2^j}.
$$

For $R\ge C(20)$, if the ant has advanced at least $R$ columns by the observed time $T$, one of two statements holds.

1. Two fresh boundaries in a subinterval have identical normalized entrance histories. That finite observation forces a permanent translating tail with positive eastward drift. One full period has already occurred by $T$.
2. The crossing took at least $R(2\log\log R-4\log\log\log R-48)$ steps.

[Ingress.passage](Langton/IngressPassage.lean) gives the alternatives. [Collision.forces](Langton/IngressView.lean) produces the permanent tail, and [fast_passage_translates](Langton/IngressPassage.lean) combines them. The same statements hold for each signed axis. A blank neighbourhood of the head alone does not meet the half-plane hypothesis.

There is also a [period bound](Langton/IngressPeriod.lean). If a finite-ink state already translates at signed speed at least $1/q$ for a positive integer $q$, it admits a period of at most $q C(2q+128)$ at the same onset. This bounds the least period. The bound is too large for a practical enumeration. Neither this result nor the escape estimate identifies an arbitrary translating tail with the standard 104-step highway.

## Why a double logarithm appears

**Replaying a boundary.** For each cut, record every forward crossing up to the observation time. Store the successive differences of the crossing positions, so the absolute starting height disappears. Suppose the head is beyond two fresh cuts and their lists agree. The ant's excursions on their far sides agree after a translation because both sides began blank. At the last two entrances, the relevant parts of the boards therefore agree. The intervening walk can be replayed indefinitely on nested half-planes. [Matching cuts](Langton/Ingress.lean)

**Counting different histories.** Without a match, every crossed cut needs a different list. A signed coordinate is coded in base $2^{b+1}$ with separate sign delimiters. Only one coordinate can vary at each cut. Allowing $b$ to grow makes the coding overhead small. A count of finite strings bounds how many lists can be short. [Encoding](Langton/IngressCode.lean)

**Paying for long gaps.** Between consecutive forward crossings of a cut, a long excursion either spends enough time near the cut or makes a forward step far behind the running record. At a fixed distance scale such a step pays for at most two cuts. The proof sums these costs over cuts and over time. [Gap estimates](Langton/IngressCost.lean) and [sums](Langton/IngressScale.lean)

**Combining scales.** Let $P_k$ count, on forward steps, the powers of two below the current distance behind the record, capped at $(b+4)k$ scales and including equality. The bill for scale $k$ is $(k+1)P_k-kP_{k+1}$. After division by $k(k+1)$ it becomes $P_k/k-P_{k+1}/(k+1)$. These differences cancel in the sum. The gain terms form a harmonic sum, and the number of scales grows logarithmically in the time bound. This gives the double logarithm. The exact relation between forward steps and displacement supplies the factor $1/2$. [Block argument](Langton/IngressSlowdown.lean) and [telescoping estimate](Langton/IngressEntropy.lean)

**Returning to the whole trajectory.** [Explicit thresholds](Langton/IngressLimit.lean) absorb the starting paint extent. Applying the bound in the direction attaining the distance at each earlier time proves the maximum-displacement statement. In particular, [arbitrarily late excursions above the bound](Langton/IngressEscape.lean) force eventual translation. The general finite-seed highway conjecture remains open.

## Check the proofs

From the repository root, with Elan installed, run

```sh
cd positive_speed
./check-december.sh
```

The script uses Lean 4.19.0 and the existing mathlib lockfile. It builds the original positive-speed project and [the December modules](Langton/December.lean), then runs [a fail-on-change axiom audit](DecemberAudit.lean). The [recorded output](DecemberAudit.txt) includes the main theorem signatures. The two discovery computations took about twelve minutes in separate local builds, in addition to the dependencies and other checks. Cached builds reuse those computations.

| Logical assumptions | Results |
| --- | --- |
| Only standard axioms from `propext`, `Classical.choice` and `Quot.sound` | Escape, first passage and period bounds, physical word census, marker classification, counts in the specified wave word, discovery equality examples and general checker soundness |
| Also `Lean.ofReduceBool` | Discovery upper bounds and their consequences, three numerical lifetime examples, and the actual three-cell family including the permanent tail |

There are four uses of `native_decide`. They check the [ten-read table](Langton/DiscoveryCertificate.lean), [thirteen-read table](Langton/DiscoveryDeficitCertificate.lean), [lifetime replays](Langton/MarkersRecords.lean) and [three-region replay](Langton/WaveWitness.lean). These steps rely on Lean's compiler and runtime. To build just the standard-axiom escape results, use `lake build Langton.IngressPeriod` after setting up mathlib.

For a quick independent simulation, run `python3 positive_speed/replay_december.py` from the repository root. It checks the discovery bounds on sample orbits, all three numerical examples up to their cutoffs, three members of the triangle family and ten subsequent highway cycles. These finite tests leave the infinite conclusions to Lean.

## Sources and scope

The mathematical starting point was the December 9 research archive `Langton-Dec09-Final-1145Z.zip` (SHA-256 `0d83101641524baa8065245706be6b7ec6d6d2df9ba43490d6512fbf599c9d1d`). Relevant notes include `markers/RECORD_INFORMATION.md`, `rank-controls/RECORD_ENTROPY_CONSTANT_AUDIT.md`, the two range audits in `rank-controls`, and `referee/THREE_BLACK_UNBOUNDED_DEFECTS.md`. The earlier two-cut criterion is credited in `rank-controls/FINITE_PREFIX_CUT_AUDIT.md` to `overlap/INGRESS_TRANSLATOR.md` in the previous three-cell archive.

The Lean development uses a discrete coding and telescoping proof for escape and a new diagonal-record argument for discovery. All inputs needed by these proofs are in the repository or pinned dependencies. The source archive is unnecessary for the build. The separate exhaustive sparse-seed census, dispersed-triple classification and copying constructions are outside this formalization.
