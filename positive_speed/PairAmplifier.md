# Why a price on consecutive crossing rows can grow exponentially

[Lean proof](Langton/PairAmplifier.lean) · [Crossings of an actual square](Langton/SquareSeam.lean)

The test below tracks **both neighboring columns**, including every bit of paint, in chronological order. The ant enters the pair from one side, follows the ordinary rule until it exits, then starts its next visit from the side just reached. A driver chooses the next entry row. Require that every two successive crossings of either outer seam differ in height by exactly one, including across the end of a repeating schedule.

**Theorem.** Suppose a proposed bound transfers an additive score from the left seam of each pair to the right seam. The price of each crossing can depend on both its row and the preceding row, and can change with depth. Suppose this transfer works for every cyclic drive just described. In $4k+2$ rows, after $k$ transfers the largest terminal price for a unit gap, summed over its two directions, is at least $(7/5)^k$ if every such sum at the first seam is at least one.

This is a limitation of a local proof strategy. **The exterior has not been shown to realize the requested entries.** The theorem gives no lower bound on the time of a real ant in a square. A proof that jointly tracks the exterior's responses may rule out these drives.

## A six-row test

Use rows 0 through 5 from bottom to top. Initially paint all six cells of the left column black and just rows 2 through 5 of the right column black. This is mask 3903, with bit $6x+y$ indicating a black square. In 24 visits the pair returns to this paint. Here L and R give the entry side and the digits give the starting row followed by each new row reached by a vertical step.

~~~text
L01 L23 L21 L23432 R3232 R3210123 L2323 L234
R54 R34 R32 R12 R10 R123 L43 L23
L45 L43 L212 R3434 R34543 L23 L43 L21
~~~

The next visit starts on the exit side of the preceding one, cyclically. Lean checks each visit against the project's [ordinary run function](Langton/Core.lean), including every read position, first exit, heading and final paint. A second direct check reverses the rows and complements the paint for the other parity.

The left seam has 28 crossings and the right has 20. For each $j$, the table gives the number of consecutive occurrences of $j$ then $j+1$. The reverse order has exactly the same count.

| $j$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Left | 1 | 2 | 7 | 3 | 1 |
| Right | 1 | 2 | 3 | 3 | 1 |

This directly rules out a common strictly positive price on all unit gaps. A potential depending on the local paint cannot correct the discrepancy if its differences cancel around the cycle.

## Varying the prices with depth

At seam $i$ write $f_i(j)$ for the sum of the prices of $(j,j+1)$ and $(j+1,j)$. The definition `Transfer` tests the cyclic score inequality in every six-row window. The seam index advances by **two columns** each time. At offset $j$, the right-hand operator $R$ uses coefficients $(1,2,3,3,1)$ on $f(j),\dots,f(j+4)$ for even $j$, in reverse order for odd $j$. The left-hand operator is $Lf(j)=Rf(j)+4f(j+2)$.

Lean proves $Lf_i\le Rf_{i+1}$ in `one_block`. The coefficients of $R$ repeat after a shift by two, so $L$ and $R$ commute. Both preserve inequalities. Iterating gives $L^k f_0(0)\le R^k f_k(0)$, using exactly the indices 0 through $4k$. Applying the operators to constant lower and upper bounds gives

$$
14^k \le 10^k \max_{0\le j\le4k} f_k(j).
$$

The theorems `price_growth` and `no_polynomial_cap` prove the resulting exponential bound and rule out every polynomial ceiling, even if a different family of prices is chosen for each size. No positivity assumption is imposed at intermediate seams.

Run `lake build Langton.PairAmplifier` in this directory to check the proof.

## One more crossing of memory

There is a separate obstruction for a **fixed** scoring function $c(x,y,z)$ on ordered triples of consecutive crossings. Start with just the site $(0,1)$ black. The following second schedule also restores the paint and has unit gaps on both tapes.

~~~text
L21012 R34 R32 R12 R34543 L4343 L23 L2121
L01 L21 L2323 L234 R54 R34 R32 R12
R10 R123 L2323 L43 L45 L4343 L23 L2121
~~~

Each cyclic triple occurs equally many times on both sides, except for four extra copies of $2,3,2$ and four extra copies of $3,2,3$ on the left. Thus the entire extra charge is

$$
4\big(c(2,3,2)+c(3,2,3)\big).
$$

Even if the prices are signed, any such common score transferring from left to right must assign nonpositive total to these two immediate returns. Lean proves this in `triple_excess` and `stationary_triples`. The exponential result above concerns prices on consecutive pairs, while the triple result assumes the same prices on both sides.
