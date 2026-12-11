# First exit in five rows and in a square

[Five-row replay](https://imfinn.github.io/langton-ant/five-row-quadratic/) · [Square replay](https://imfinn.github.io/langton-ant/square-cubic/) · [Theorem statements and axiom report](BoardAudit.txt)

**Updated results.** [The exact five-row limit and the square upper bound](GROWTH.md) extend the constructions below. Both are kernel-checked. Run `./check-growth.sh` for the new results and see the [axiom report](GrowthAudit.txt).

The ant uses the unbounded plane throughout. It turns right on white or left on black, flips the current cell, then advances. A $w$ by $h$ board consists of the lattice sites with $0\le x<w$ and $0\le y<h$. The ant starts inside in any heading, and every initial black square lies inside. The first exit counts the move that lands outside, even if the ant returns later. See [the definitions](Langton/SquareStack.lean) and the shared [state and update rule](Langton/Core.lean).

## Maximum time in five rows

Let $M_5(N)$ be the largest first-exit time over all allowed starts on a board of width $N$ and height five. For every $N\ge18$,

$$
\frac{N^2+18N-193}{2}\ \le\ M_5(N)\ \le\
24\left\lfloor\frac{N^2}{4}\right\rfloor+4(N-1)+2.
$$

[FiveQuadratic.lean](Langton/FiveQuadratic.lean) proves that the maximum is attained, gives both bounds and proves $M_5(N)=\Theta(N^2)$ using mathlib's asymptotic relations. The [sharper theorem](GROWTH.md) now proves that the leading constant of the maximum is exactly ½ and the remainder has linear order. This improves the order obtained from the [earlier construction](../five_row/) addressing [Etse’s fixed-height question](https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/html/LIPIcs.MFCS.2026.49/LIPIcs.MFCS.2026.49.html#S5).

* **Lower bound.** Put $n=\lfloor(N-18)/4\rfloor$. Two arms separated by two columns perform $n+4$ complete rounds. [BoardLowerCalls](Langton/BoardLowerCalls.lean), [BoardLowerArms](Langton/BoardLowerArms.lean) and [BoardLower](Langton/BoardLower.lean) certify all the intermediate boards. After the final reset, the ant spends another $4n+17$ moves reaching $(3,-1)$. [BoardLowerExact](Langton/BoardLowerExact.lean) gives the exact exit time $8n^2+120n+313$. Padding the right by up to three columns preserves this bottom exit. Following the last sweep improves the earlier inequality $N^2+16N\le2M_5(N)+186$.
* **Upper bound.** [BoardUpperCert](Langton/BoardUpperCert.lean) checks finite tables for both checkerboard classes. A completed excursion returns one or three rows away, with weight 1 or 5. [BoardUpperWalk](Langton/BoardUpperWalk.lean) telescopes the potential differences for nested excursions. [BoardUpperPlane](Langton/BoardUpperPlane.lean) applies this accounting to actual trajectories. For the seam after $i$ columns, the total crossing bound is $12\min(i,N-i)+2$. Since the depths sum to $\lfloor N^2/4\rfloor$, summing and interleaving vertical moves gives the [claimed upper bound](Langton/BoardUpper.lean). It applies even with arbitrary paint outside.

## A cubic lower bound in a square

Restrict to starts on an $N$ by $N$ square that eventually follow the cyclic 104-turn standard word with a nonzero translating displacement. Write $E(N)$ for their maximum first-exit time and $H(N)$ for their maximum time to the **earliest** permanent match of the standard word, allowing any cyclic phase. The optimizing starts may differ. For all $N\ge26$,

$$
10E(N)\ge(N-25)^3+720,\qquad 10H(N)\ge(N-25)^3.
$$

[SquareCubic.lean](Langton/SquareCubic.lean) proves attainment and a lower limit of at least $1/10$ for each maximum divided by $N^3$. The exit statements also hold without the highway restriction. Every state has a unique first exit, by the unbounded-radius theorem in [EscapeClock](Langton/EscapeClock.lean). The construction changes the seed with $N$. It does not establish a cubic upper bound or settle the eventual behavior of arbitrary finite seeds.

### One witness for both delays

Choose $n=\lfloor(N-22)/4\rfloor$ and $k=\lfloor(N-13)/10\rfloor$. We always use $2k+1$ layers so that the last one points west. Using an odd number can leave space for an extra layer. It avoids a second launch argument and retains the asymptotic constant.

1. The [tile proof](Langton/TilePassage.lean) certifies a crossing of $4n+6$ columns by five rows in $T=8n^2+52n+64$ moves. [TileCalculus](Langton/TileCalculus.lean) composes local passes and [TileSweeps](Langton/TileSweeps.lean) handles unbounded repetition.
2. [StackRoute](Langton/StackRoute.lean) moves and rotates the tiles and composes routes on disjoint sets of cells. [StackLayers](Langton/StackLayers.lean) joins each pair of crossings with connectors of six and fourteen moves. The clock reads $F=(2k+1)T+20k$ at the launch.
3. [StackReplay](Langton/StackReplay.lean) checks finite traces by kernel reduction. [StackLaunch](Langton/StackLaunch.lean) proves the forward paint condition returns after 104 moves with shift $(-2,2)$. This proves the exact infinite tail, starting at phase 80 of [standardWord](Langton/MarkersWord.lean).
4. [SquareStack](Langton/SquareStack.lean) compares the white read at $F-1$ with the black read at $F+103$. The discrepancy excludes every earlier 104-periodic start. The same ant first leaves the square at $F+72$.

At $N=422$ the proof uses 81 layers, starts the highway at 6,907,184 and exits at 6,907,256. The board guides visualize the same witnesses. Their JavaScript is independent of the proofs.

## Reproduce the checks

With elan installed, run these commands from the proof repository root.

~~~sh
cd positive_speed
./check-extensions.sh
~~~

The package pins Lean and mathlib to 4.19.0. The script builds the entry modules and checks the [board](BoardAudit.lean), [strip](StripAudit.lean) and [velocity](VelocityAudit.lean) audits. It fails for any reported axiom outside the standard set of propext, Classical.choice and Quot.sound. To check only the two board theorems after installing the mathlib cache, run these commands in the same directory.

~~~sh
lake build Langton.FiveQuadratic
lake env lean --trust=0 BoardAudit.lean
node ../docs/five-row-quadratic/verify.cjs
node ../docs/square-cubic/verify.cjs
~~~

Node is optional and only used for the last two replay tests.

## Construction sources

The five-row potential and two-arm construction come from *Langton Five-Row Quadratic Confinement*. The crossing tile and highway launch draw on *Langton Six Routes Final* (delay chains) and *Langton One Hour Research Results* (stack tail). The proofs here include the five-row final sweep, the pitch-five stack, disjoint connectors and the odd-layer specialization. All definitions and certificates needed to reproduce the Lean proofs are in this repository.
