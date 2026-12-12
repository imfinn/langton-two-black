# Both colors can give cubically many pairs

**The quadratic estimate is false.** For every $N\ge76$ there is a coloring of the $N\times N$ square, a starting cell and a direction for which the same first exit satisfies

$$
\frac{(N-9)^3}{4}\le t\le \frac{N^3}{4},
\qquad \min(W,B)\ge \frac{N^3}{40}.
$$

Here $t$ includes the move that leaves the square. The ant reads white before turning right and black before turning left. It then flips and moves. For $0\le i<i+2<t$, count $W$ when both reads are white and $B$ when both are black. The middle read can be either color. Every example uses a single ant on the plane with all initial black cells inside the square.

![Initial paint and read counts on a 40 by 40 example](TwinStack.svg)

The example in the figure is small enough to show each square. The marked start is white and faces west. Each numbered strip has seven rows. Connecting paths carry the ant from top to bottom.

## What Lean proves

| Statement | Declaration |
|---|---|
| The simultaneous bounds above hold for one start per side length. | [Twin.cubic_both](Langton/TwinCubic.lean) |
| Every integer $C$ fails on every side $N\ge\max(76,40C+1)$ for a suitable start. | [Twin.exceeds](Langton/TwinCubic.lean) |
| The hypothesis of the earlier conditional proof is false. | [Twin.not_budget](Langton/TwinCubic.lean) |
| The maximum of $\min(W,B)$ is attained for each $N>0$ and fails the Big-O estimate at infinity, even with real constants. | [Twin.maxRarer_attained and Twin.maxRarer_not_isBigO](Langton/TwinAsymptotic.lean) |
| For the unrestricted maximum first-exit time $T(N)$, $4T(N)\ge (N-9)^3$ for $N\ge15$. | [Twin.square_lower](Langton/TwinCubic.lean) |
| $\liminf_{N\to\infty}T(N)/N^3\ge 1/4$. | [unrestricted_square_liminf_quarter](Langton/TwinLimit.lean) |

The previous [square construction](Langton/SquareCubic.lean) gave $1/10$ and also controlled the start of a standard highway. The new $1/4$ applies to unrestricted first exit. The ant's behavior after exit is unspecified. The coefficient $1/4$ is asymptotically exact for the displayed family. The optimum over all starts is unknown here.

A [reflected version](PACKED.md) fits a strip every eight rows and improves the unrestricted exit coefficient to $5/16$. The simultaneous pair-count bounds above use the original spacing of ten rows.

## How the count grows

The [construction note](TwinExperiment.md) specifies the initial column masks and connecting paths. For $N\ge15$ take $n=\lfloor(N-11)/4\rfloor$ and $K=\lfloor N/10\rfloor$. Each of $K$ strips uses $n$ rounds. In one round the ant returns to the same position and heading while shifting the endpoint of each arm. The round takes $40n+140$ moves and has at least $16n+70$ equal pairs. We can discard every pair that straddles a join in the proof.

Including the initial sweep, last three moves and connectors gives

$$
t=K(40n^2+160n+83)+(K-1)(4n+17),
\qquad W+B\ge Kn(16n+70).
$$

The second inequality implies $10(W+B)\ge (N-9)^3$. The [paint imbalance lemma](Langton/PairChronology.lean) gives $W+B\le 2\min(W,B)+N^2+2$. Indeed, each white read adds one black square and each black read removes one. The sum over the two endpoints of each pair counts every interior read twice, with a bounded endpoint correction. Combining the two inequalities proves the claim for both colors.

## What remains for a cubic upper bound

The [earlier sufficient condition](Langton/PairCriterion.lean) charged equal pairs individually. The new family rules out that approach. Its exit times are cubic, so it leaves a global cubic upper bound possible.

[Reversal.time_bound](Langton/TwinReversal.lean) gives another way to count. Project onto either $z=x+y+1-N$ or $z=x-y$. Each incoming velocity $v$ is $+1$ or $-1$. At each of the first $t-1$ turns, record $d=v_{\rm in}-v_{\rm out}$, which is $0$ or $\pm2$. Assign the turn to a center within half a unit of its level. Centers are integers or half-integers. Opposite reversals can cancel on one level or at the midpoint of two neighboring levels. A different center may be chosen on each visit. Let $R$ be the sum, over centers, of the absolute value of the signed total at that center. Lean represents each center by twice its value.

For **every** legal grouping,

$$
t\le 1+4N+N^2+2NR.
$$

To see why, a move satisfies $1=\Delta(zv)+zd$. Sum twice this identity through the first $t-1$ moves. The endpoint contribution is at most $4N$. Replacing twice each level by its assigned doubled center costs at most $\sum |d|$. By the [alternation of the turn at each visited site](Langton/DiagonalPaint.lean), $\sum |d|\le t-1+N^2$. The grouped terms cost at most $2NR$. Rearranging gives the stated bound.

**The unresolved step** is to prove that each run admits some projection and grouping with $R\le CN^2$ for one universal $C$. [Reversal.cubic_of_budget](Langton/TwinReversal.lean) proves this would imply $T(N)\le (2C+6)N^3$. [Reversal.quadratic_needed](Langton/TwinThreshold.lean) proves that on some boards of every side $N\ge76$, every choice leaves $R\ge N^2/16$.

An [independent experiment](check_reversals.py) pairs opposite reversals by increasing level. On a second pattern of side 396, the $x+y$ count drops from 1,076,544 to 18,284 when neighboring levels are allowed. The $x-y$ count drops from 1,076,346 to 18,286. These are finite tests. The second pattern plays no role in the Lean proofs.

## Reproduce

Run the commands from the directory containing the Lake manifest. The [audit script](check-twins.sh) builds the modules, runs Lean 4.19.0 with trust level zero on [TwinAudit.lean](TwinAudit.lean), and checks each printed axiom list against the standard three. The [saved output](TwinAudit.txt) includes the exact statements. The two optional Python scripts use only the standard library.

~~~sh
./check-twins.sh
python3 -B check_twin_stack.py
python3 -B check_reversals.py
~~~

The optional [C++17 test](check_small_reversals.cpp) checks the time inequality on every initial configuration through side four. It also replays an 8 by 8 board that exits after 354 moves. For that example it checks a lower bound on every grouping by enumerating subsets of positive reversal levels. Only negative reversals within one level of the subset can match those positive reversals. The excess must remain, and the total signed imbalance fixes how many negative reversals also remain. A matching achieves this bound in each projection. The minimum residuals are 66 and 68, so a bound with $C=1$ for all sizes would already fail. This finite calculation is independent of the Lean development.

~~~sh
c++ -O2 -std=c++17 check_small_reversals.cpp -o /tmp/check_small_reversals
/tmp/check_small_reversals
~~~
