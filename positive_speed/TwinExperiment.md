# A square with cubically many equal reads of each color

Let $c_i$ be the color read at time $i$, just before flipping the cell. For a first exit at time $t$, count $WW$ and $BB$ among $(c_i,c_{i+2})$ with $0\le i<t-2$. The two cells in a pair are diagonally adjacent. For every $N\ge76$, there is an $N$ by $N$ board whose first exit has **both** $WW\ge N^3/40$ and $BB\ge N^3/40$.

This rules out a uniform quadratic bound on $\min(WW,BB)$. These examples take cubic time, so they remain consistent with a cubic upper bound on first exit. They also improve the lower limit of the maximum first-exit time divided by $N^3$ from $1/10$ to at least $1/4$ for unrestricted boards.

## The two-column pattern

A useful search was to try all two-column, four-row patterns and short lists of boundary crossings. Can a pattern accept a sequence of visits from the left, pass the very same sequence to its right, and then recover its original colors? The following one works. Rows increase upwards. A 1 denotes black.

```text
row 4    0 1
row 3    1 1
row 2    0 0
row 1    1 0
```

A visit begins heading east and ends by returning west. The three pairs of entry and return rows are $(1,2)$, $(1,4)$, $(3,4)$. The first and third visits turn back within the two columns. During the middle visit the ant makes all three visits to the pattern on its right. The two original columns recover their colors after 40 local moves, excluding moves in the neighbor.

Extend to seven rows, numbered 0 through 6. Each integer below describes one column, with bit $y$ giving the initial color in row $y$. Adjacent words concatenate and exponents repeat a word.

| Word | Masks | Role |
|---|---|---|
| $X$ | 42, 88 | Two-column pattern extended to seven rows |
| $C$ | 64, 97, 49 | Right endpoint |
| $A$ | 67, 61 | Two columns left beyond the right endpoint |
| $L$ | 66, 60 | Reflected, complemented $A$ |
| $G$ | 78, 30, 63 | Reflected, complemented $C$ |
| $X'$ | 39, 85 | Reflected, complemented $X$ |
| $D$ | 33, 85 | Center at the start of each round |
| $M$ | 38, 84 | Initial right arm |
| $V$ | 56, 81, 81 | Initial right end |

The important boundary case is $XC$. The three visits have the same entry and return rows, and the final word is $CA$. Consequently, $X^kC$ becomes $X^{k-1}CA$ for $k\ge1$. The last copy of $X$ is consumed. The reflected time reverse of this process grows the left arm.

## One seven-row tile

For $n\ge 1$, place the word $L^{n+1}G M^n V$ in columns 0 through $4n+7$. Start at $(4n+7,5)$ heading west.

1. In $20n+80$ steps the ant reaches $(2n+5,1)$ heading east.
2. At this position and heading, the word after $j$ complete rounds is
   $$L^{n-j} G (X')^j D X^{n-j} C A^j.$$
   A round moves one copy from the right arm to the left. Each round takes $40n+140$ steps. There are $n$ rounds.
3. Three more steps land at $(2n+4,-1)$ heading south. The tile has taken $40n^2+160n+83$ steps.

The repeated twenty-step passages each contain eight equal pairs. The proof can ignore pairs straddling two passages. To control the less frequent color, [PairChronology](Langton/PairChronology.lean) gives $WW+BB\le 2\min(WW,BB)+N^2+2$ from the change in total black area. Thus a cubic lower bound on the sum forces a cubic lower bound on each color.

## A stack with a single ant

Use $m$ tiles with bottom rows at $0,10,\ldots,10(m-1)$, starting in the top tile. After each tile except the bottom one, the ant follows $(E,S,E,N)^{n+2}$ and then $E,S,E,S,W,S,W,S,W$. These are directions **after** the turn. Each connector cell is painted black for a left turn and white for a right turn. It takes $4n+17$ moves to reach the next tile in its required position and heading. The final exit is through the bottom of the square.

When $N\ge\max(4n+11,10m)$, the time is
$$t=m(40n^2+160n+83)+(m-1)(4n+17).$$

For example, $n=5k$, $m=2k+2$, $N=20k+20$ give $t/N^3\to 1/4$. For every $N\ge 15$, choosing $n=\lfloor(N-11)/4\rfloor$ and $m=\lfloor N/10\rfloor$ gives $(N-9)^3\le 4t$. This yields the [lower limit for worst-case first exit](Langton/TwinLimit.lean). These boards make no promise about when the ant enters a highway after exit.

## Independent replay

Run `python3 check_twin_stack.py` from this directory. The [script](check_twin_stack.py) builds the initial square, then runs the ant one step at a time until it leaves. It checks the landing and time, and tests the following exact counts on sample inputs. The Lean argument only needs lower bounds for the counts.

$$WW=m(8n^2+44n+23)+3(m-1),\qquad BB=m(8n^2+40n+24)+2(m-1).$$

| $n$ | $m$ | $N$ | Exit time | $WW$ | $BB$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 20 | 283 | 75 | 72 |
| 5 | 4 | 40 | 7,643 | 1,781 | 1,702 |
| 22 | 10 | 100 | 230,575 | 48,657 | 47,778 |
| 50 | 22 | 220 | 2,382,383 | 488,969 | 484,570 |
| 48 | 48 | 490 | 4,806,127 | 987,357 | 978,142 |

The proof uses [checked local passages](Langton/TwinTileCalculus.lean), [entry](Langton/TwinLaunch.lean), [arm sweeps](Langton/TwinSweeps.lean), [complete tiles](Langton/TwinPassage.lean), [connectors](Langton/TwinLink.lean), [disjoint stacking](Langton/TwinSquare.lean), and [the resulting bounds](Langton/TwinCubic.lean).
