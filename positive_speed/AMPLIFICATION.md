# Can a repeated crossing pattern grow across a strip?

[Lean proof of the extreme-row identities](Langton/AmplifierEdge.lean) · [Finite search in C++17](check_amplification.cpp)

A way to make a long delay is to send a repeated sequence of crossings through a strip of columns. If each block could insert more repetitions while recovering its paint, a later pass might reuse that same block. Two tests constrain this idea.

* **Proved in Lean.** On an extreme row, restoring the paint forces equality of crossing counts on the two sides of a strip. For a complete reset, even the two histograms of crossing heights cannot differ by a nontrivial scale and vertical shift.
* **Exhaustive finite experiment.** Adding a separate trigger allows individual columns to gain repetitions. In each of four bounded searches, a checked integer inequality bounds the total gain through arbitrarily many compatible columns. The last table lists the height and schedule limits. This experiment is separate from the Lean proof.

The general cubic upper bound on first exit remains open here. A construction could change paint between passes, use several interacting triggers, or go beyond the tested schedules.

## The extreme-row obstruction

Consider a row segment of width $w$. The ant starts and finishes off the segment. Each visit has its vertical move on the inward side of the row, as happens on the lowest or highest row visited inside a strip. Count all crossings in either direction on the two vertical seams at the ends of the segment.

At a lowest-row cell with horizontal arrivals, the ant must turn north. Its successive visits read alternating colors, so the incoming sides alternate. At a lowest-row cell with vertical arrivals, it always comes from above, so the outgoing sides alternate. The arrival axis is fixed at each cell by checkerboard parity. The same argument works upside down at the top.

Thus the two adjacent seams differ by at most one crossing on that row. They have equal counts if the cell recovers its color. Summing across the segment gives

$$
|C_{\rm left}-C_{\rm right}|\le w,\qquad
C_{\rm left}=C_{\rm right}\quad\text{if the row is restored}.
$$

See `bounded_transfer`, `exact_transfer` and `equal_repetitions` in [AmplifierEdge.lean](Langton/AmplifierEdge.lean). The exterior path may be arbitrarily complicated.

For a whole strip, require the ant to start and finish outside it, visit the strip at least once, and restore every cell inside. The lowest row visited in the strip then occurs with equal positive multiplicity on both boundary seams. Indeed, the visit uses a horizontal edge, and exact equality propagates its positive count across the row. Hence the two crossing histograms cannot be of the forms $p\,m(y)$ and $q\,m(y-d)$ unless $d=0$ and $p=q$. Lean proves this in `common_minimum` and `no_amplifier`. No agreement in chronological order is needed.

In particular, if a nonempty repeated word contributes $m>0$ crossings on such a restored row, then $p$ copies on one side and $q$ on the other satisfy $mp=mq$. Even adding the same fixed trigger on both sides still forces $p=q$ if this row stays extreme. To evade this argument with a word and a trigger returning in the same orientation, the trigger would have to extend beyond both extremes of the repeated word. This is a necessary condition.

## The finite experiment

Fix an even height $h$ and rows $0,\ldots,h-1$. Work one column at a time. Each **visit** is a horizontal arrival, a vertical step, then a horizontal departure. Next time, enter from the side just reached. The driver can choose any even entry row. Taking even rows for horizontal arrivals fixes one checkerboard phase. Vertical reflection with a color complement exchanges the two phases.

A **schedule** is a positive number of visits which uses both seams, never leaves the height range vertically, and returns exactly to its initial paint and initial side. Choose a base schedule and a trigger schedule with the same initial paint and side. Run $k$ copies of the base and one trigger. The boundary word on each side then has the form

$$
P^k F.
$$

Here a word lists the rows crossed on one seam, in chronological order, including crossings in both directions. The right word is recorded with row labels $h-1-y$ to put it into the next column's frame. In this frame the first parity of each word is even for a left start and odd for a right start.

Compatibility compares **cyclic** words in a regime with arbitrarily many base repetitions. It requires matching the ordered patterns on neighboring seams, allowing the point at which we begin reading a cycle to shift. A compatible chain in this model can still be impossible to realize with one actual ant. The driver supplies no exterior route.

### Comparing repetitions of different lengths

Write $P=U^a$ with $U$ the shortest even-length root. Rotate $U$ to its lexicographically least form $Q$ starting with an even row. If rotation is needed, write $U=AB$ with $Q=BA$. A cyclic rotation gives

$$
(AB)^{ak}F\ \sim\ (BA)^{ak-1} BFA.
$$

Move all complete copies of $Q$ at either end of the remaining trigger into the long repeat. The normalized word is $Q^{ak+c}G$, where $c$ includes the minus one for a nontrivial rotation. Its graph vertex is $(Q,G)$.

This comparison uses the long repeat to fix the phase. In two descriptions of the same arbitrarily long cyclic word with bounded triggers, there is an arbitrarily long overlap of the periodic portions. Agreement over a full common multiple of the periods forces the same repeated sequence there. The least primitive rotation therefore agrees. Cutting inside this overlap at that phase and stripping full periods from the two ends gives the same remaining trigger.

Give $Q$ weight $w(Q)$ equal to the total occurrences of its lowest and highest rows. In a base schedule the extreme rows occur equally often on each side. Indeed, a visit to either extreme must use one of its horizontal edges, and the reset makes those edge counts equal. The checker explicitly verifies

$$
a_L w(Q_L)=a_R w(Q_R)
$$

for every base. Therefore the change in the weighted number of periodic copies is independent of $k$. Assign the directed edge from the left vertex to the right vertex gain

$$
g=c_R w(Q_R)-c_L w(Q_L).
$$

At a matching seam the normalization and its count agree, so these gains add along a chain. Counting occurrences on the extreme rows keeps a change in the spelling of the base from masquerading as growth.

### Example of a positive edge

In six rows start from the left with mask 5, meaning rows 0 and 2 black. The base uses two visits. The trigger uses twelve. Here the letters denote actual entry and departure sides and the digits denote actual rows.

~~~text
Base      L01R R01L
Trigger   L23R R45R R23L L01R R01L L01R R01L L01R R01L L01R R01L L45L
~~~

Both schedules restore mask 5. The base words are `01` and `45` after reflecting the right labels. The trigger words are `230101010145` and `210345454545`. The second trigger ends in four copies of `45`. The first has no complete `01` at either end. This edge has gain $4\cdot 2=8$. Its endpoint vertices differ, so chaining such gains requires compatible intermediate schedules.

### How an arbitrarily wide chain is checked

Initialize $p(v)=0$ at every vertex. Repeatedly enumerate the edges, raising $p(v)$ to at least $p(u)+g$ for an edge $u\to v$. The checker reports success only after an entire pass leaves all labels unchanged. At that point every edge satisfies

$$
g\le p(v)-p(u).
$$

Summing over any finite path bounds total gain by the largest label, independent of the number of columns. In particular every cycle has nonpositive gain. The implementation aborts on failure to stabilize within 64 passes. No such cutoff is used as evidence of success.

## Reproduction and limits

~~~sh
c++ -std=c++17 -O3 check_amplification.cpp -o /tmp/amplification
/tmp/amplification --deep
~~~

The program uses GCC or Clang. Omitting `--deep` runs the first three cases. The first two length limits count visits in **each** schedule and in their **sum**. The last row additionally requires both normalized triggers $G$ to have at most three pairs of row labels each. The other rows have no effective trigger limit. Both starting sides and every paint mask are included. Distinct choices producing the same edge are counted separately.

| Height | Each | Sum | Schedule pairs examined | Edges retained | Positive edges | Bound on total gain |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 14 | 16 | 30,648 | 30,648 | 4,619 | 8 |
| 6 | 14 | 16 | 24,308,400 | 24,308,400 | 3,975,730 | 10 |
| 8 | 10 | 12 | 22,361,536 | 22,361,536 | 3,210,837 | 6 |
| 8 | 10 | 16 | 751,016,032 | 18,407,258 | 68,907 | 4 |

The two eight-row tests overlap. Each bound applies to paths in its own graph. No result here requires every physical trajectory to admit this particular decomposition into a base and one trigger.
