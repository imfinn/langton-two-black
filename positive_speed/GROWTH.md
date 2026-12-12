# First exit for Langton’s ant

[Five-row limit](Langton/FiveConstant.lean) · [Square lower bound](PACKED.md) · [Square upper bound](Langton/SquareCritical.lean) · [Axiom report](GrowthAudit.txt) · [Reproduction script](check-growth.sh)

Take the usual ant on the plane. On white it turns right, on black it turns left, then it flips the cell and moves one step. A board is the set of integer sites in $[0,w)\times[0,h)$. First exit counts the step landing outside. The maximum allows **every internal starting cell, heading and initial coloring** with black sites inside. The upper bounds also permit arbitrary paint outside. See [Core](Langton/Core.lean) and [SquareStack](Langton/SquareStack.lean).

| Board | Result for the maximum first-exit time | Lean trust |
| --- | --- | --- |
| $N$ columns, five rows | $M_5(N)=N^2/2+\Theta(N)$, hence $M_5(N)/N^2\to 1/2$ | Standard axioms only |
| $N$ by $N$ | $\liminf T(N)/N^3\ge 5/16$ and $T(N)=O(\alpha^N)$ for $\alpha=(3+\sqrt{17})/4\approx1.7807764064$ | Standard axioms only |

The square lower bound is cubic. **Whether $T(N)=O(N^3)$ remains unresolved by these arguments.** No conclusion about highway onset follows from an upper bound on first exit.

## Five rows

For every $N\ge18$ the Lean theorem `fiveRows_bounds` gives

$$
\frac{N^2+18N-193}{2}\le M_5(N)\le
2\left\lfloor\frac{N^2}{4}\right\rfloor+454(N-1)+2.
$$

The limits hold along every sequence of widths tending to infinity. The lower estimate uses the [existing two-arm witness](Langton/FiveQuadratic.lean) including its final sweep. The [previous upper bound](https://github.com/imfinn/langton-two-black/blob/4766435ead20c8cfc819a5ecc4b262725fb44949/positive_speed/BOARDS.md#maximum-time-in-five-rows) had quadratic coefficient 6. The new upper estimate reduces it to ½, matching the example family. The gap between the linear terms is still large. The theorem `fiveRows_linear_remainder` establishes the order of the discrepancy without assigning a linear coefficient.

### How the upper estimate works

A seam is a line between columns. Pair a crossing to the right with the next return to the left. The entry and return rows are of opposite parity, so there are six possible letters for each entry parity. For a sequence of complete excursions, the proof uses three words.

* $W$ records the paired crossings.
* $B$ pairs each return with the next entry, giving a true excursion in the opposite direction.
* $C$ lists the nested excursions at the next seam. The current column retains its five paint bits as it handles successive requests.

[ArmSharp](Langton/ArmSharp.lean) proves that $B$ and $C$ occupy strictly shorter time intervals. This is what licenses induction on actual runs. It works even if the nested word has more letters. [SharpLocal](Langton/SharpLocal.lean) proves coverage of all local responses by structural induction, without a time cutoff.

For each word an automaton sums integer increments and adds a final state value. The tables enforce

$$
4|W|\le S(W),\qquad S(W)\le\max(450,2+S(C)).
$$

At depth $w$ this gives $2|W|\le w+225$. Two possibly unmatched ends raise the crossing bound to $w+227$. Reflecting the trajectory and applying the same argument from the other side gives at most $\min(i,N-i)+227$ crossings at seam $i$. Those distances sum to $\lfloor N^2/4\rfloor$. Accounting for alternating horizontal and vertical moves, and the last step, gives the asserted upper bound. [SharpCredit](Langton/SharpCredit.lean) and [SharpLimit](Langton/SharpLimit.lean) contain these deductions.

The [certificate guide](sharp_certificate/README.md) describes the search and the table format. The tables contain 67,513 automaton rows and 461,822 product rows across the two parities. The checker examines 528,006 admissible product transitions. The search produces candidate integers. The verifier checks coverage, state validity, endpoint inequalities and every required successor by kernel reduction. A separate Python implementation checks the reconstructed tables.

## Square boards

For $N\ge26$, let $T(N)$ be `unrestrictedSquareExit N`. The available inequalities are

$$
\frac{5(N-8)^3}{16}\le T(N)\le
1+\min\left\{2{,}285{,}109\left(\frac{57}{32}\right)^{N-1},
76{,}356{,}000{,}000\,\alpha^{N-1}\right\}.
$$

[PackedLimit](Langton/PackedLimit.lean) proves the lower bound and the exact limit $5/16$ for one family. The [construction and proof guide](PACKED.md) also covers the reduction to counting visits to the main diagonal. The earlier [SquareCubic](Langton/SquareCubic.lean) family gives $1/10$ and controls highway onset as well. [SquareDiagonal](Langton/SquareDiagonal.lean) and [SquareCritical](Langton/SquareCritical.lean) prove the two upper estimates. The smaller coefficient makes the first estimate useful for many finite widths. The second gives the smaller asymptotic base. The exponential order improves the $O(3^N)$ bound in [Hao Ke’s clock paper](https://www.kehao.me/papers/langtons-ant-clock/). This comparison makes no claim of priority.

### Why signs of moves help

Fix one signed diagonal $k=ax+by$ with $a,b\in\{-1,1\}$. Every incoming heading has sign $+1$ or $-1$ according to the change it makes to $k$. Assign tilt $+1$ to a turn that preserves the sign and $-1$ to a reversal. The incoming axis at each site is fixed by checkerboard parity. As the site flips on every visit, its tilts alternate. Consequently the absolute value of a weighted sum of tilts over a run is at most the sum of absolute site weights over the board. [DiagonalPaint](Langton/DiagonalPaint.lean) proves this cancellation.

A run cannot contain the six successive incoming signs `+++---`. For example, in the $x+y$ projection the headings east, north, east, south, west, south would return to the starting site and require a second sign-preserving turn there. The first visit flipped the site. [DiagonalWord](Langton/DiagonalWord.lean) generalizes the test to arbitrary first returns.

The finite certificates read signs **backwards** from the end of a run. A state records a prefix of the signs from the current time into the future. Prepending one sign either gives an impossible first return or retains a certified prefix with an integer price. This makes the correction depend on the moves of the ant. It need not be a function only of position and heading.

### The two weights

The [first table](Langton/DiagonalCertificate.lean) has 102 states. A proof in [DiagonalBarrier](Langton/DiagonalBarrier.lean) exhibits a simple path with signed arrivals of the form `…+++−+−−−…`. For every valid table in this one-rate format the base $r$ must satisfy $2r^2>3r+1$, or $r>\alpha$. This explains why tuning just this certificate does not give a polynomial upper bound. It places no lower bound of this size on the duration of an actual run.

The [second table](Langton/CriticalCertificate.lean) uses 95 states. Let $z$ be the signed diagonal coordinate centered on the square and let $s=3/2$. Each head correction has the form

$$
(u+v\alpha)\alpha^z+w s^z
$$

with integer $u,v,w$. A fixed multiple of each weight pays for the tilt. After subtracting the tilt term, each permitted move gains $X\alpha^z+Ys^z$. The [integer tests](Langton/CriticalTable.lean) and [coefficient conversion](Langton/CriticalPrice.lean) certify one of the following.

* $X=0$ and $Y\ge1$.
* $X\ge100{,}000$ and $Y\ge-50$.

Both pay at least $s^z-1/2$, as proved in [DiagonalPair](Langton/DiagonalPair.lean). Of the 153 priced transitions, 29 have zero leading gain. Exact arithmetic uses $2\alpha^2=3\alpha+1$. No floating-point estimate enters the theorem.

Sum the inequalities along a run. Only the two endpoint corrections and the uncanceled flips remain. Sum again over the four signed diagonals. The four slow weights at any site sum to at least four by pairing opposite signs, so after the four half-unit deductions each step still contributes at least two. Two geometric series in the spatial coordinates bound the total available weight by a constant times $\alpha^{N-1}$. [DiagonalPairSum](Langton/DiagonalPairSum.lean) and [SquareCritical](Langton/SquareCritical.lean) finish the proof.

### What a cubic upper bound would take

Call the line between two consecutive columns a seam. The total number of crossings over the $N-1$ internal vertical seams counts exactly the horizontal moves before the final exit. The axes alternate. As a result, a bound of $CN^2$ on each seam would give at most $2C(N-1)N^2+2$ steps. A bound on the **average** number per seam of that same order is equivalent to a cubic time bound. [SquareSeam](Langton/SquareSeam.lean) proves these reductions. It also proves that some boards have at least one seam with $\Omega(N^2)$ crossings.

[SquareBoundary](Langton/SquareBoundary.lean) proves the required order for the two seams immediately adjacent to the outer columns. Each carries at most $2\lfloor N^2/4\rfloor+2$ crossings. The argument adapts [Etse’s boundary bounce argument, §4.2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/html/LIPIcs.MFCS.2026.49/LIPIcs.MFCS.2026.49.html#S4.SS2). At a boundary the ant can enter the outer column from just one side, apart from its initial pose. In an interior column it can arrive from either side and undo the progress measured by the boundary potential. A promising next step is to control the combined cost of those reversals across neighboring seams. The interior estimate is a hypothesis in `square_cubic_of_interior_seams` and remains open.

### Additional limitations of simpler arguments

* [SquareClockBarrier](Langton/SquareClockBarrier.lean) shows that a clock $H(\text{position},\text{heading})+F(\text{whole board})$ gaining one at every internal update has range at least $3^{N-5}/\sqrt N$ for $N\ge4$, even in one checkerboard phase. Its proof adds inequalities at blank and singleton boards to cancel $F$, then sums over rectangles. The [weighted Delannoy recurrence](Langton/SquareTimeDelannoy.lean) also yields an [upper bound](Langton/SquareTimeUpper.lean) of $15\cdot3^N/\sqrt N$ for exit by a clock of that kind.
* [SixRowObstruction](Langton/SixRowObstruction.lean) rules out two particular local cost inequalities at height six, including one remembering the previous return. The local histories used for the obstruction need not coexist on one physical board. The result gives no lower bound on six-row exit times.

## Reproduce and inspect

From the directory containing `lakefile.toml`, with elan, Python 3.9 or later, and `shasum` installed, run

~~~sh
./check-growth.sh
python3 check_diagonals.py
./sharp_certificate/rebuild.sh
~~~

The package pins Lean and mathlib 4.19.0. The first command checks the data hashes, builds the relevant modules with Lake and runs [GrowthAudit](GrowthAudit.lean) with `--trust=0`. The two optional checks use only the Python standard library. One reads the square tables directly from their Lean source. The other regenerates the large tables from the two compressed weighted automata in a temporary directory, verifies them and compares every packed byte. The bundle contains all certificate inputs. No optimization solver is needed.

For the square proof alone, after obtaining the mathlib cache, run `lake build Langton.SquareCritical Langton.SquareDiagonal Langton.DiagonalBarrier Langton.SquareBoundary`. For the five-row theorem run `lake build Langton.FiveConstant`.

Both proofs use only standard Lean axioms. The [loader](Langton/KernelLoad.lean) builds trees of natural-number literals. The external data, generator, search algorithm and loader supply candidate values only. The [verifier](Langton/SharpVerifier.lean) recomputes the obligations on those values. Each of the 1,808 disjoint intervals in [FiveKernel](Langton/FiveKernel) is checked by `decide +kernel`. [KernelRows](Langton/KernelRows.lean) proves they cover both tables and [SharpSound](Langton/SharpSound.lean) connects those checks to the general five-row argument. The [audit](GrowthAudit.txt) lists the exact dependencies. The script rejects any declaration that uses axioms outside `propext`, `Classical.choice` and `Quot.sound`.

The first build is computationally substantial. Lake can build eight independent parts of the five-row proof in parallel and reuses checked modules. On machines with limited memory, use `LEAN_NUM_THREADS=2 ./check-growth.sh` to reduce parallelism. When editing the data, rebuild `Langton.KernelData` from a clean package build directory so the loader reads the new files.
