# Why the third column needs information from outside

[Lean proof](Langton/PairDriven.lean) · [Independent replay](check_pair_driven.py) · [Actual square runs](Langton/SquareSeam.lean)

Consider three columns numbered 0, 1 and 2. A request places the ant in column 2 on an even row heading west. The ant must turn, flip and move until it leaves the strip through its right edge. Every other exit is forbidden. Paint persists between requests. An external driver can choose the next even entry row freely.

**Theorem.** At height $N=18m+2$, three columns can complete at least $m^3$ requests and restore the entire facing column. Each individual request takes at most 22 ant steps. Hence even this restricted driven process admits no uniform quadratic bound on the number of completed requests. The theorems `Langton.PairDriven.cubic_trace` and `Langton.PairDriven.no_quadratic_trace` state these facts directly in terms of an executable checker.

**Scope.** A real ant has to travel through the exterior to get to its next entry row. The driver discards this constraint. One cannot use this construction as a lower bound on real square-board exit time. Even cubically many crossings concentrated on one seam would be compatible with a quadratic average over a linear number of seams. The obstruction concerns arguments that try to bound each seam quadratically using only the three columns on one side and the entry parity.

## The construction

At sites with $x+y$ even the incoming axis is horizontal. There, write + for black and − for white. At all other sites the incoming axis is vertical, and the symbols are reversed. A flip always switches the symbol. The two lemmas `horizontal_turn` and `vertical_turn` check the sign convention against the project's ordinary ant rule. `localRun` implements a pair of consecutive turns and flips per iteration. Lean checks the following two eight-row windows by kernel reduction. The table reads from low to high row.

| Window | First global row | Column 0 before → after | Column 1 before → after | Column 2 before → after |
| --- | --- | --- | --- | --- |
| Source | even | `-----++-` → `-++-----` | `-----+--` → `-+------` | `--------` → `++++----` |
| Sink | odd | `+--+++++` → `+++++--+` | `++-+++++` → `++++++-+` | `++++++++` → `++++----` |

The source uses these 18 local entry rows in order.

~~~text
2 2 0 4 4 2 2 4 2 2 2 2 4 2 2 6 4 4
~~~

The sink replaces each local entry $y$ by $7-y$. In columns 0 and 1 each window exchanges two adjacent four-row blocks. In column 2 the source creates four pluses while the sink creates four holes. An immediate bounce on column 2 alone can exchange any adjacent `-+` for `+-`. Enter at the even row of the pair.

Stack two bands with $2m$ four-row blocks each. Place a single padding row below the lower band and $2m+1$ rows between bands. In each band initialize the first $m$ blocks to the first kind in its window and the last $m$ to the second kind. The facing column starts with $8m+1$ pluses followed by $10m+1$ minuses. Both bands can exchange neighboring blocks in the same order until the two groups have traded places. This takes $m^2$ paired exchanges.

After each paired exchange, use immediate bounces to carry the four pluses toward the four holes and restore the facing column. Each exchange uses at least $m$ such requests. The explicit replay uses $40m+24$ requests per paired exchange, including the two window traces. Lean uses the weaker bound needed to exclude quadratic growth. `Driven.execute` combines the local derivations into one list of requests over the whole strip.

## Reproduction

Run the following commands from the Lean project directory.

~~~sh
lake build Langton.PairDriven
python3 check_pair_driven.py
~~~

The Python replay uses physical black and white paint, four headings and the ordinary one-step update. It checks the entire board after every paired exchange. For example, at height 362 the replay completes 329,600 requests in 697,600 internal ant steps. Exterior travel is omitted. The Lean proof works for every $m$ and uses no Python results.
