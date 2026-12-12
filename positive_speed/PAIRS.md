# First exit through the lens of two adjacent columns

[Lean statements and axiom report](PairAudit.txt) · [Verification script](check-pairs.sh) · [Current square bounds](GROWTH.md)

**The general cubic upper bound remains open in this work.** The first four vertical cuts at either edge of a square together contribute at most $64N^3$ crossings. The unproved part is the total for the remaining cuts. The [seven-row construction](TWINS.md) refutes the proposed quadratic estimate on repeated colors two moves apart.

## Results for actual runs

Work on the unbounded plane with the usual turn, flip, move rule. The square consists of the sites $0\le x,y<N$. Count the move that lands outside as step $t$ of the first exit. The number $C_i$ counts crossings between columns $i$ and $i+1$ on the first $t-1$ moves, in either direction. Thus $i=0$ denotes the first cut. The ant can start anywhere inside, in any heading and with any initial coloring.

| Statement | Lean |
|---|---|
| For the second cut from either end, $C_i\le4\lfloor N^2/4\rfloor+2$. | [square_second_seam](Langton/PairSquare.lean) |
| $C_{i+2}\le 4\lfloor N^2/4\rfloor+4NC_i+2$, and the reverse inequality with the two counts exchanged. | [square_pair_transfer](Langton/PairSquare.lean) |
| Summing over the first four and last four cuts, counting overlaps once, gives at most $64N^3$. | [boundary_sum](Langton/PairSquare.lean) |
| A uniform cubic upper bound is equivalent to $\sum_{4\le i<N-5} C_i=O(N^3)$. | [square_cubic_iff_core](Langton/PairSquare.lean) |

The factor of $N$ in the transfer prevents an iteration to the center at cubic cost. The first and second cuts cost $O(N^2)$ each. Applying the transfer once to each makes the third and fourth cuts cost $O(N^3)$ each. Applying it again would permit quartic growth. The constant 64 is a convenient overestimate.

## Why a pair helps at the boundary

Suppose the ant enters the two columns from the right at height $y$ and next leaves them on the same side at height $z$. Look along the first vertical move, calling that direction forward. On each intervening row a successful crossing flips both cells. If the ant reverses, the rows just crossed allow it to retrace its path. Back at the entry row the flipped entry cell sends it forward again. At the earlier turning row the attempted crossing then fails. The proof records the paint on these intervals in [PairGate](Langton/PairGate.lean) and checks the actual updates in [PairReturn](Langton/PairReturn.lean). It implies $z-y$ is nonzero and in the first vertical direction. This uses the row order as well as the paint.

Give a black cell in row $j$ weight $2j+1-N$ with a minus sign for a horizontal arrival site and a plus sign for a vertical arrival site. Checkerboard parity fixes the arrival axis. Sum the weights in both columns. A correction for the ant's position and heading makes every move internal to the pair preserve the corrected sum. The entry and exit together contribute exactly

$$
4|z-y|-2\ \ge\ 2.
$$

That pays for the two exterior crossings. The total available change of the paint sum is at most $4\lfloor N^2/4\rfloor$. At a wall, before first exit no visit can pass out through the other side. Two unmatched endpoints cost at most two crossings. For an interior pair the opposite side can be crossed. [PairMoment](Langton/PairMoment.lean), [PairCredit](Langton/PairCredit.lean) and [PairSeam](Langton/PairSeam.lean) handle this case with a charge of $4N$ for each such crossing.

The two-row geometry is related to [Etse, §4.3.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/html/LIPIcs.MFCS.2026.49/LIPIcs.MFCS.2026.49.html#S4.SS3.SSS1). The exact return and moment argument appears in the project's research archive #606, “Exact layer structure, two-column moment law, and symbolic response compilation”, §§2–3. Here the argument is implemented for prefixes of ordinary square-board runs, with both endpoints and both orientations included.

## A real obstruction in the interior

For each even $k\ge2$ there is a genuine run segment inside a square of side $k+6$. The ant returns to its initial position and heading. Both columns 2 and 3 have their entire initial paint again. The three crossing counts around them are

$$
(C_1,C_2,C_3)=(4,4k+4,4).
$$

On a 100 by 100 square this gives $(4,380,4)$. The external paint changes, so the same segment need not repeat. [PairWitness](Langton/PairWitness.lean) rules out an estimate on every such prefix using any size-independent function of the neighboring counts plus the change of a function of the two columns and ant pose. The latter function may depend on the size and cut. A size-dependent allowance or global accounting is still possible.

There are also limitations in models that let an external driver select entry rows. [Three columns](PairDriven.md) can then accept cubically many requests. [A cyclic two-column example](PairAmplifier.md) forces exponentially growing prices in a particular scheme scoring pairs of crossing rows and obstructs a fixed scheme scoring triples. **These driven examples are not counterexamples to the cubic conjecture.** They omit the need for one exterior ant trajectory to realize all the entries in order.

## Why the equal-color estimate fails

For the $t$ reads before first exit, count pairs $(i,i+2)$ with $0\le i<i+2<t$. Their sites always lie in neighboring columns and neighboring rows. Let $W$ count pairs that read white twice and $B$ count pairs that read black twice. The middle color is arbitrary. The following bounds hold for every run.

$$
t\le 2N(W+B+1)+1,\qquad |W-B|\le N^2+2.
$$

For the first inequality, use the first two turns to choose an axis of progress. When those turns agree, use the outgoing direction of the first turn. When they disagree, use its incoming direction. Double the distance from the rear edge in that direction and add one in the first case. This integer lies between $0$ and $2N-1$. Whenever the reads two moves apart differ, the chosen direction stays the same and the integer increases by one. Only an equal pair can reset it. For the second inequality, count white reads as $+1$ and black reads as $-1$. Their sum is the change in total black paint. Summing over the two endpoints of every pair counts each interior read twice, with a bounded correction at the ends. See [PairChronology](Langton/PairChronology.lean).

The following estimate was proposed for some fixed $C$ and **every** initial board, position and heading.

$$
\min(W,B)\le C N^2.
$$

[PairCriterion](Langton/PairCriterion.lean) proves that this would imply $t\le (4C+9)N^3$, the requested average crossing bound and hence matching cubic order. The hypothesis is called `PairChronology.Budget`. The [new disproof](Langton/TwinCubic.lean) gives a start with $\min(W,B)\ge N^3/40$ on every side $N\ge76$. The [research note](TWINS.md) covers the stronger first-exit lower bound and a different sufficient condition using signed reversals.

An earlier search found a $48\times48$ board that exits on step 28,688 and has $W=B=7,187>3\cdot48^2$. [PairReplay](Langton/PairReplay.lean) proves a packed simulation agrees with the ordinary ant. [PairRecord](Langton/PairRecord.lean) gives the initial mask and checks the trajectory in segments by kernel reduction. This is one finite example and sets no asymptotic lower bound on the constant.

## Verification

Run from the directory containing the Lean 4.19.0 toolchain and Lake manifest. The first command builds the proofs, checks their axiom lists and fails on an unexpected dependency. The optional independent replays require Python 3 and Node.js.

~~~sh
./check-pairs.sh
python3 check_pair_driven.py
node check_pair_runs.cjs
~~~

The [ordinary-run checker](check_pair_runs.cjs) tries all 4,213,000 initial states on squares of sides one through four. It also checks 125 members of the reset family, the 48 by 48 example and six members of the existing cubic lower-bound family. For example, the 422 by 422 family member exits on step 6,907,256 with $W=99,004$ and $B=131,716$. These tests are separate from the Lean proofs.
