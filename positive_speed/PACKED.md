# Longer delays on square boards

[Interactive replay](https://imfinn.github.io/langton-ant/square-stacks/) · [Lean statements and axioms](PackedAudit.txt) · [Check the proofs](check-packed.sh) · [Other board bounds](GROWTH.md)

On a square of side $N$, let $T(N)$ be the greatest first-exit time over initial colorings, starting cells and headings. Coordinates run from $0$ to $N-1$. Turn right on white or left on black, flip the cell and move. Count the step that lands outside. All initial black sites in our examples are inside the square.

**For every $N\ge26$ there is a start whose first-exit time $t_N$ satisfies**

$$
5(N-8)^3\le16t_N\le5N^3.
$$

Consequently

$$
\lim_{N\to\infty}\frac{t_N}{N^3}=\frac{5}{16},
\qquad
\liminf_{N\to\infty}\frac{T(N)}{N^3}\ge\frac{5}{16}.
$$

The exact limit is for this family. The order of growth of the maximum remains open here. The [earlier seven-row family](TWINS.md) gives $1/4$ and refutes a proposed estimate on pairs of colors. The [five-row layers](Langton/SquareCubic.lean) give $1/10$ and also control highway onset. Our reflected strips make no assertion about the orbit after exit.

![Visit counts for five strips and four connecting paths on a square of side 39](../docs/square-stacks/packed.svg)

## Making room for one more strip in every forty rows

The earlier stack used a new seven-row strip every ten rows. Changing the initial color of just two cells at the end of one arm lets the ant reuse part of the bottom row of the strip it has just finished. It needs one fresh row in the gap. The next strip is reflected and its colors are exchanged. Five strips now fit where four did before.

1. **Prepare a strip.** With the low bit denoting the bottom row, the list of seven-bit column masks from left to right is $A L^n G M^n V$. Here $A=[67,61]$, $L=[66,60]$, $G=[78,30,63]$, $M=[38,84]$ and $V=[56,81,81]$. For $n\ge1$ start at $(4n+7,5)$ facing west. The [strip proof](Langton/PackedTile.lean) checks the entry sweep, $n$ rounds of $40n+140$ moves each and the final three moves. The ant exits south to $(2n+4,-1)$ with row zero black from $x=0$ through $2n+3$.
2. **Reuse that row.** Starting in the gap, the successive move directions are `(W N W S)^(n+2) W N W S W S E S E`. Each four-step block uses two white cells in the gap and two black cells above. The [connector](Langton/PackedLink.lean) finishes at $(-1,-3)$ facing east. Only the short turn in the margin needs extra black cells outside the strip.
3. **Reflect and repeat.** [Reflection with a color exchange](Langton/PackedMirror.lean) preserves the rule. Place the bottom rows at heights $0,8,\ldots,8(m-1)$, starting in the top strip. Use $x\mapsto3+x$ in the first strip and $x\mapsto(4n+8)+1-x$ in the second, alternating down the stack. The [assembly proof](Langton/PackedSquare.lean) shows that no connector spoils a future strip and that the bottom strip ends the run at the first exit. The [replay model](../docs/square-stacks/model.js) gives executable initial paint.

For $4n+13\le N$ and $8m\le N+1$ with $n,m\ge1$, `Packed.stack` gives a genuine first exit at

$$
m(40n^2+160n+83)+(m-1)(4n+17).
$$

Take $n=\lfloor(N-13)/4\rfloor$ and $m=\lfloor(N+1)/8\rfloor$. At $N=39$ this gives $5\cdot2483+4\cdot41=12579$ moves. Asymptotically each strip costs $5N^2/2$ moves and there are about $N/8$ strips. The connectors contribute only $O(N^2)$. [PackedLimit.lean](Langton/PackedLimit.lean) proves the integer estimates and the limits in `Packed.clock_spec`, `Packed.clock_limit` and `unrestricted_square_liminf_five_sixteenths`. The last statement uses extended nonnegative reals so it needs no preliminary cubic upper bound.

## Could one diagonal give a cubic upper bound?

For an exit at time $t$, count positions at times $0,\ldots,t-2$. This omits the starting cell of the exit move. Each of the two projections $x-y$ and $x+y+1-N$ has $2N-1$ possible values. For each line, let $V$ count the visits to it, with repeats.

[DiagonalCenter.lean](Langton/DiagonalCenter.lean) proves that the following three **conjectures** are equivalent when each is allowed its own universal constant $C$.

| Lean predicate | Required bound for every start |
|---|---|
| `Center C` | $V\le CN^2$ on the single fixed line $x=y$. |
| `Peak C` | In at least one of the two directions chosen per run, $V\le CN^2$ on every line. |
| `Both C` | $V\le CN^2$ on every line in both directions. |

* Translate a board into a square of side $2N$ to put any chosen line $x-y=j$ on the main diagonal. The original trajectory is a prefix of the new run. This takes `Center C` to `Peak (4*C)`.
* [Fold.doubled](Langton/DiagonalFold.lean) places a reflected copy beside the exit edge, with the colors from the end of the original run complemented. The first $t$ read positions are followed by their reflected reverse. The larger run lasts **at least** $2t$ moves. A busy line in either direction is now visible in both. This takes `Peak C` to `Both (4*C+1)`, allowing one missed final position.
* `Both C` includes `Center C`. Summing the $2N-1$ bounds in a single direction gives [the conditional cubic estimate](Langton/DiagonalVisits.lean). In particular, `cubic_of_center` gives $T(N)\le1+8CN^3$ under `Center C`.

The implication from the diagonal conjecture to a cubic bound is one-way here. **No universal $C$ has been proved.** The order $N^2$ would be sharp. For every $N\ge152$, `center_lower` gives a start with at least $(N-1)^2/64$ visits to $x=y$.

There is an unconditional [corner bound](Langton/DiagonalFringe.lean). For any chosen corner, the entire triangle at Manhattan distance at most $d$ from that corner receives at most $400077(57/32)^d$ visits. The estimate is independent of $N$ for fixed $d$. In particular, $5d\le12\lfloor\log_2 N\rfloor$ gives at most $400077N^2$ visits. Only the interior lines remain in `peak_iff_interior`.

### Two failures of coefficient one

| Side | Exit | Visits on a sum line | Visits on a difference line | Conclusion |
|---:|---:|---|---|---|
| 10 | 594 | 101 on $x+y=10$ | 104 on $x-y=-1$ | Both directions exceed 100. |
| 12 | 899 | 85 on $x+y=13$ | 155 on $x=y$ | The main diagonal alone exceeds 144. |

[DiagonalTen.lean](Langton/DiagonalTen.lean) checks the start and every move of both examples. These disprove `Peak 1` and `Center 1`. A [heuristic search](check_diagonal_search.cpp) tested 14,080,000 candidates across 11 sizes, scoring the main diagonal and the weaker of the two peaks separately. Its [saved examples](diagonal-seeds.csv) furnish lower bounds only. A [Python replay](check_diagonal_seeds.py) checks those 22 examples and the additional ten-square example, including the reflected reverse paths.

## Other approaches to the upper bound

* [Neighboring columns](PAIRS.md) give a cubic bound for the sum of crossings over the first and last four cuts. The remaining problem is to bound the sum for interior cuts.
* For reads two moves apart, let $W$ and $B$ count white-white and black-black pairs. [Twin.cubic_both](TWINS.md) gives $\min(W,B)\ge N^3/40$ for some start at every $N\ge76$. This rules out a uniform quadratic bound on the smaller count.
* [Amplifier.no_amplifier](Langton/AmplifierEdge.lean) treats a run segment that starts and ends outside a strip of columns, visits it and restores every cell inside. If its two boundary crossing histograms are $p\,m(y)$ and $q\,m(y-h)$, then $h=0$ and $p=q$. The lowest visited row must have equal, positive counts on both sides. The [separate finite search](AMPLIFICATION.md) tests four classes of schedules with an extra trigger. Neither argument settles the case of changing paint or general crossing patterns.

## Reproduction

With elan and Python 3, run the following in the proof repository. The first build obtains the pinned dependencies for Lean 4.19.0. The scripts build their targets and check the axiom list for each audited declaration.

~~~sh
cd positive_speed
./check-packed.sh
./check-twins.sh
./check-pairs.sh
~~~

The [reflected-strip audit](PackedAudit.txt) covers 50 declarations, the [equal-pair audit](TwinAudit.txt) covers 48 and the [neighboring-column audit](PairAudit.txt) covers 46. All use only axioms from `propext`, `Classical.choice` and `Quot.sound`. The audits include conditional results with the hypotheses shown above.

The following optional checks run independently of Lean from the same directory. The last two programs rerun the searches and may take longer.

~~~sh
node ../docs/square-stacks/verify.cjs
python3 -B check_diagonal_seeds.py
python3 -B check_twin_stack.py
python3 -B check_reversals.py
node check_pair_runs.cjs
python3 -B check_pair_driven.py
c++ -std=c++17 -O2 check_small_reversals.cpp -o /tmp/langton-small
/tmp/langton-small
c++ -std=c++17 -O3 check_diagonal_search.cpp -o /tmp/langton-peaks
/tmp/langton-peaks > /tmp/langton-peaks.csv
c++ -std=c++17 -O3 check_amplification.cpp -o /tmp/langton-amplification
/tmp/langton-amplification --deep
~~~
