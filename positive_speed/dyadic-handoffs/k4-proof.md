# Four ranks with a fixed cap on every row and column

**Formalization update.** Both finite conclusions below are now [proved in Lean](../Langton/K4.lean) for every observation length. This document records the original mathematical route. The [proof guide](../K4.md) explains the changes, including the sample measure in §4 and the use of spatial periods directly in §5.

## Claim and scope

Fix nonnegative integers R and K. In a T-call recording of the ordinary square-grid ant, select completed versions, each a White write and the **next** read at the same site, Black. Suppose that at every time cut, on each individual row and each individual column, at most K selected versions are live. Let e count calls not used as an endpoint. Draw an arrow from I to J if

    w_I < w_J < r_I < r_J     and     ‖z_I − z_J‖∞ > R.

Let m be the maximum number of vertex-disjoint four-arrow paths. The conclusion is

    e + m ≥ c(R,K) T

for all sufficiently long recordings, for some positive c. In particular the sparse capped stationary branch used in B93b cannot support a powers-of-two tower at k = 4. The claim concerns fixed K on **both** axes and complete matching in the limit. It allows the initial board to vary. It gives no such conclusion if the cap grows along the sequence or a positive fraction of calls remain unpaired. It does not establish eventual translation.

Assume the conclusion fails. Delete a maximal packing of four-arrow paths, adding at most 10m holes. Acyclicity lets us rank all remaining versions 0 through 3 by longest incoming path. Ranks increase strictly along arrows. The cap persists and the fraction of holes tends to zero. The same reasoning below will use a second alphabet of just two ranks at a possibly larger fixed separation.

## 1. What passes to a rooted limit, even for pieces

Here are the exact finite data that suffice. There is a finite totally ordered list of calls. It may be a concatenation of calendar pieces with o(T) breaks. Inside pieces the true ant step holds. The incoming axis at a site agrees throughout the list by the physical checker. The selected versions form disjoint pairs of calls, White then Black on the same site, with no intervening use. The threshold rank rule and the line caps hold in the total order. There are o(T) holes. The length tends to infinity. No step is required at a break. In particular we never run an ant through an artificial join.

Root at a uniformly chosen call. Keep the partial chronological successor and predecessor within pieces, and the partial mate involution. For every finite word of moves in these generators keep definedness, equality and order of the reached calls, their headings, signs and ranks. Spatial offsets from the root are determined along generator words by unit steps and zero mate displacements. Extract a common subsequence for all finite tests by compactness of the product of finite alphabets. Each generator is a partial injection missing o(T) points in domain and range. Thus all finite words are defined almost surely in the limit, and changing root by any such word preserves the law. Every finite test holding at a typical root is seen in finite samples by discarding null cylinders. Null exceptions may be removed at all reached vertices at once.

Call a two-sided chronological orbit a role. Distinct roles are totally ordered with all calls of one before all calls of the other. Indeed there is no intervening call between a pair related by a calendar step, and finite segments of one role are contiguous. The reached graph is connected. All calls are paired with the correct sign, same site and no intervening use. On a given role successive visits to a site alternate by pairing adjacency, even when the first Black or last White has its mate on another role. A family (a,b), a < b, consists of the actual payments from a to b. A family crossing a role cut means a lies to its left and b to its right. All caps apply to finite collections across such cuts by choosing a finite test and the last writer of the collection. The same holds for cuts inside a role.

**Clipping.** Let F(d) be the largest finite first positive return delay to the origin among White launches with heading arbitrary and Black set in the radius-d square, or zero for an empty list of returns. F(d) exists by finiteness. No algorithm for the unrestricted clock is needed. In an internal pair longer than F(d), some site farther than d first queried Black strictly inside the pair was Black at its opening. Otherwise keep only the needed nearby first Blacks and reproduce the interval through return by first disagreement. The distant Black has a genuine earlier writer, therefore an incoming crossing at distance greater than d. The reverse clock reads the same sites in reverse order with signs complemented, arriving opposite the old departure, and reverses the ranks. The same test applies to it.

**Pure roles and contact on every role.** On a role receiving no external inputs, the duration of internal pairs is bounded uniformly by rank induction. Start at the separation threshold and successively replace d by max(d,F(d)) once per rank. A counterexample at a rank needs a lower-ranked internal pair of duration greater than the preceding d by clipping and unit speed. The board of internal versions live just before a call is confined to a bounded square about the head. This board and the heading determine the signed future. Earlier terminal Whites never queried again may be dropped. Conversely the signed future recovers that board from first Black queries. Finitely many centered states along the bi-infinite calendar give a bounded whole signed period by determinism, taking arbitrarily early starts. Its displacement is nonzero since confinement to finitely many sites is impossible. At a recurrent site maximizing x+y among recurrent sites, both neighbors used at all late visits must be lower. The incoming axis fixes the turn there, contradicting alternation. The inverse pure case follows by reversing the clock. A role with no external contact would be pure. On a strictly traversed coordinate line all internal pairs there cannot account for every call, by the line calculation below. So every role has an external contact.

**Line calculation (F28).** A finite segment with endpoints strictly on opposite sides of a column changes at least two sites of that column. Group its visits into entry and subsequent pre-exit pairs. Weight each net change by +1 on a horizontal incoming axis and −1 on a vertical one. A through pair has opposite signs and contributes ±2, a return pair zero. There are oddly many through pairs. The weighted sum is 2 modulo 4 and telescopes at each site, whose net contribution has magnitude at most one. The row version is identical. This applies inside any single continuous calendar, including one in a limit.

**Escape and local finiteness.** By the two-sided ergodic theorem for the calendar shift, the mean velocity exists with the same value toward either end, and the forward frequency of external calls exists. The latter is positive almost surely. On the invariant zero-frequency event the integral of the external-call indicator is zero, so no calendar date could be external there. At most K external output sites and K external input sites of any one role occur on a fixed column, by the cap immediately after and before the role, interpreted via finite tests. The same holds on rows. A vanishing velocity component would give only o(n) distinct coordinate levels over the first n steps, contradicting the positive frequency. Thus each role tends to opposite infinities on each axis. It visits each column finitely and meets it, and likewise each row. F28 gives an external contact on every such line.

In a finite sample the sum over all pairs of the number of strictly intermediate calls in the pair's own column is at most KT, by charging each call to the versions then live. At a random endpoint the probability of at least N such calls is at most 2K/N. The event that N distinct such calls are exhibited by finitely many generator words is a countable union of finite tests. The bound passes first to finite unions, then to the whole event. Thus each edge spans only finitely many intermediate roles almost surely, since each intermediate role meets that column. Connectivity gives finiteness of every interval between two roles.

**Priority.** For each external call, record polarity, rank and the number of intervening roles to the mate. The mark is measurable since the role relation is a countable union over finite chronological shifts and intervening roles can be witnessed by finite lists of generator words. This countable mark recurs at arbitrarily early and late dates on that role almost surely. The partner role is fixed by the mark, since the order is locally finite. The sites go arbitrarily far. For two distinct families

    (a,b), (c,d) with a ≤ c ≤ b ≤ d

every represented rank of the first is smaller than every represented rank of the second. For distinct endpoints use remote representatives. With a shared endpoint choose the order there by this recurrence. If b=c the second writer is chosen before the first reader on that common role. Denote the least represented rank by q. At a role the families in neighbor order have strictly increasing ranks. There is at most one neighbor per represented rank. Every family has infinitely many shared sites, so by the escape and velocity conclusions the two velocity lines agree (take directions of unbounded shared site vectors). Thus the entire connected graph has one tilted line. Its primitive integral normal λ is in a finite list up to sign, since following incoming edges strictly down in rank leads to a bounded-period pure source.

**Infinitely many families at some cut.** If all cuts had finitely many straddlers, begin with one edge interval. Extend its right end by the furthest-reaching edge starting at or before the current end and ending beyond it. The maximum exists by cut finiteness. After the first choice the starts strictly increase, since each previous maximum excluded any further extension from the same or an earlier start. Successive chosen edges increase strictly in priority. Thus the right extension terminates. Extend left by the reverse rule. The right end stays closed. This gives a finite interval closed under all mates. But from any site in a mate-closed union one can step to another site of larger λ. Indeed the visits of a pair together use at least three of the four neighbors, by opposite signs and the common checker. Two of the four neighbors increase λ. Iteration gives λ growing at least linearly in the number of steps, with distance growing at most linearly. On each of finitely many roles λ(z) = o(‖z‖) at infinity by its nonzero velocity on the common line. This is a contradiction.

## 2. Two ranks are impossible

In the setting of §1 with ranks 0 and 1 only, take any cut. For a rank-0 straddling family the writer has no input and no earlier receiver by priority. Every external contact of this writer is therefore an output held across the cut. Each column has at least one by F28. At most K such families are possible, since their writers are distinct. In reverse, rank-1 straddlers have distinct buyers with no output and no later supplier, and there are at most K. This contradicts the infinite-cut conclusion of §1. This proof works for the disconnected samples above and does not invoke a two-rank classification.

## 3. Controlling traffic deep inside a four-rank role

Return to four ranks. A rank-0 external edge starts on a pure source. A rank-3 external edge ends on an inverse pure source. In each role Y all external contacts of ranks 0 and 3 therefore lie on at most two bands of uniformly bounded λ-width. Indeed there is at most one neighbor per rank, and the corresponding pure role has bounded period. If Y itself is the pure end, use its own band. Write these bands as ranges of λ. Their positions are unrestricted.

We need a uniform visits-per-site bound only far from these two bands, in the sense of λ. This adapts the deep portion of E107 §§1–2. Set

    h = max(R+2,F(R)),   H = max(h,F(h)).

An internal lifetime longer than h has rank 1 or 2 by clipping in both clocks. At the writer z of a rank-1 lifetime longer than H the first opening Black paid farther than h exists and has rank 0. It must be external, since an internal one would have duration greater than h. Denote its site by f. Up to the landing at f the path is a compact radius-h launch, by retaining the nearby first Blacks. No completed four-arrow path at R occurs strictly before that landing. All pairs completed there are genuine internal pairs.

For clarity, there are uniform constants such that every such prefix either has bounded length or, after bounded prelude, follows one of finitely many genuine translating rays up to landing (A78b §1). Here is the non-effective justification. Among finitely many launches, one that ever completes a four-arrow path has a finite first such completion date. On one that never does, all lifetimes beginning sufficiently late are uniformly bounded. Indeed ignore the finitely many initial Black erasures and assign longest-incoming-path ranks to all completed pairs. Rank-0 late pairs are bounded by F(R). Induct by clipping at the previous bound enlarged to R. A distant entering pair has lower rank and greater duration than that bound. Earlier exceptional writers are finite in number and all their finite erasures can be passed before this induction step. Thus at late dates the pending Blacks that will actually be read fit within bounded radius, so two centered active boards and headings repeat. They give identical signed futures. Zero displacement is excluded by the extremal argument in §1.

If z is sufficiently deep, a bounded prefix or a ray parallel to the velocity line cannot reach the rank-0 band. On a transverse ray each fixed phase meets that band at uniformly boundedly many sites, because λ changes by a nonzero integer each period. For each z and fixed band registration this bounds the number of candidate f sites uniformly, although their locations can depend on the registration. Distinct lifetimes based at z are disjoint and cannot use the same external first Black. This bounds the count of long rank-1 writers at z. Reversing time bounds long rank-2 erasers, hence also their writers at the same site.

Every finite calendar segment is realizable by setting each queried site to its first sign, by alternation. A run consisting solely of endpoints of internal pairs of length at most H has uniformly bounded length. In any subsegment every net change comes from a pair straddling one of the two end cuts, at most 2H sites in total. F28 confines the run to a bounded box. A repeated absolute local board and pose within the box would force confinement by determinism, already excluded. Consequently every visit lies within a fixed number of steps of a long endpoint or an external call. Each site has at most two external calls on one role. Increasing the required normal distance by the maximum variation over those steps yields constants C,M such that a site at normal distance greater than C from Y's bands is visited by Y at most M times.

## 4. Restrict space and the graph together

Form an undirected graph on roles using families with **any** actual occurrence of rank 1 or 2. Its maximum degree is two by §1, including when different ranks occur in one family. Thus at most 2N+1 roles are within graph distance N of a chosen role. This is the specific use of four ranks. Merely taking all nearby sites, without restricting the roles, would leave no such growth estimate.

Suppose the λ-width of individual roles is unbounded. Work inside a typical component, or take a sequence at the same R,K. Take N tending to infinity. Write B for a common upper bound on the sum of the absolute coefficients of the finitely many normals. Choose a role X wide enough to have a visited site z whose λ-value is farther than C+BN from the extreme-contact bands of **all** roles in its middle-rank graph ball of radius N. This is possible because there are at most 2(2N+1) bands of uniformly bounded width, even allowing all their positions to depend on X. Enlarge them by another B when counting covered levels. A walk with step at most B in λ cannot skip an uncovered level by more than B. Thus a sufficiently large span, of order exceeding a fixed multiple of (N+1)², suffices.

For 0 ≤ r ≤ N take all calls satisfying both

    graph distance of their role from X ≤ r,
    physical sup distance of their site from z ≤ r.

Write T(r) for their count. All are deep for their own role and none are extreme-rank external calls. By §3,

    r+1 ≤ T(r) ≤ M (2r+1)³.

The lower bound uses the first r forward steps from the chosen visit on X. The upper bound multiplies roles, sites and visits per role per site. Multiplying successive ratios T(r)/T(r−1) gives some r in the second half of the range with T(r)−T(r−1) = o(T(r)). In fact the minimum shell fraction is at most 2 log(M(2N+1)³)/N. Use these r for successive N.

Read the finite retained set in its inherited order. Break the calendar whenever the next call is not the true successor. Each missing successor or predecessor is charged to the outer shell, by unit moves within a role. A missing mate likewise requires a shell call, since an internal mate is at the same site in the same role and an external mate is at the same site just one graph step away. Leave these endpoints as holes. Keep all other pairs. Pair adjacency and the checker are inherited, and the cuts still obey K. Indeed, for any simultaneous collection the last retained writer precedes the earliest retained reader in the original order as well. Every such violation would be a finite violation in the original samples.

Change the separation threshold to h. Any retained pair of rank 0 or 3 is internal, so has length at most h in its original calendar. A crossing would put an endpoint strictly inside this lifetime in that very calendar and therefore within distance h. Such a pair participates in no arrow at the new threshold. Give it either new rank. Give old rank 1 the new rank 0 and old rank 2 the new rank 1. All arrows strictly increase. The retained lists are now precisely the forbidden two-rank sequence of §§1–2, with o(T) breaks and holes. This contradiction proves a uniform bound W on the transverse width of each role. The transverse positions of different roles need not be bounded together.

## 5. From individual widths to bounded periods

Here is an oblique version of the B84 argument. It also avoids presupposing periodicity of mixed roles. Orient the common primitive displacement vector u=(a,b) so a>0. Each role has a uniform bound on visits per site now. At a site, two consecutive visits cannot both avoid the two lower-λ neighbors. With only the two higher neighbors available the fixed checker forces the same sign. Each contact with a lower neighbor uses a call there, and a single lower-neighbor call can serve at most one such adjacency to this site, by the turn rule. Thus a bound m on the lower neighbors gives at most 1+4m visits. Start below the minimum and induct for at most W+1 levels. Since λ has nonzero y coefficient, each role uses at most W+1 sites per column. Let M' bound calls per column.

Write S_i for the support of role i and D_i for its last Whites. For each family i→j define

    T(i,j) = D_i minus the union of S_h over actual buyers h of i with h<j.

These are precisely the terminal versions of i held until just before j. At each removed site the first intervening visit must itself be by a buyer of i. Any subsequent rewrite belongs to its new author. Conversely any actual earlier payment removes the site. Thus T(i,j) is nonempty, and the union of T(i,j) over all actual suppliers i of j gives the correct initial Black mask on **every site queried by j**. A first Black has such an earlier mate. A retained site touched by j must be paid there. No assumptions are made about unused sites.

For a set use as cost the least positive p for which translation by p u preserves the set in both directions, or infinity if none. Suppose all entering T of one role have cost at most P ≥ 1. Their union is a surrogate starting board invariant under P! u. This includes the empty-input case.

Rotate by a half-turn if needed to orient the motion east. For each integer column x, list in calendar order every eastward entrance from x−1 into x. The list has length at most M'. Record the λ-values of the entrance sites relative to this role's minimum, and x modulo a·(P!). There are uniformly finitely many labels. Two equal labels translate one list to the other by a multiple of P! u, since λ has nonzero y coefficient. The full surrogate is invariant by that shift. Within a bounded number of consecutive columns two labels repeat.

Before the first entrance no site in the eastern half-plane has been used. Starting at that entrance, an excursion staying there is determined until it exits to the west. The later entrances are specified by the list. Induct over the returning excursions, updating the eastern board. The last entrance never exits. Hence the two last entrances at the repeated labels have translated identical signed futures. They occur in strictly increasing order from the lower to the higher column, since the walk must cross the latter column after its last entrance at the former. If their horizontal distance is d, the time gap is at most M'd. Indeed in any sufficiently far eastern d-column slab the translated copies of the intervening word contribute one call per phase.

Use bounded windows of columns tending to minus infinity. The earlier of these two last entrances tends to the chronological past, by two-sided escape. Fix the two bounded gaps along a subsequence. The equalities of futures now give a whole signed period with the stated translation, bounding the costs of the support and terminal mask. In particular a finite nondecreasing bound Φ(P) ≥ P suffices, uniformly over all roles. This is a prepared-board statement. No upper bound on the spacing between different roles' bands was used.

## 6. The descent and contradiction

For clarity the following argument works with infinite costs as well. On a contiguous interval of roles assume all entering families and all internal families of priority less than q have cost at most P. We bound the cost of every internal family by a finite Θ_q(P) ≥ P by downward induction on q. Priorities are the least represented ranks in the original graph throughout.

Take Θ₄(P)=P. Given Θ_(q+1), start with L₀=P and iterate

    L_(t+1) = Φ(Θ_(q+1)(L_t))!

using monotone majorants. If an internal family i→j of priority q has cost exceeding L_(t+1), all inputs to i have cost at most P by priority and the entering assumption. So D_i has cost at most Φ(P). Some earlier actual buyer h with i<h<j must have support cost exceeding Φ(Θ_(q+1)(L_t)). Otherwise the factorial above would give a common spatial period in the difference formula.

Restrict to (i,h]. Its entering families still have cost at most P. An old internal edge entering it either equals i→h or precedes it by priority, hence has priority below q. If every internal priority-q edge of this new interval had cost at most L_t, the induction hypothesis would bound all its internal costs by Θ_(q+1)(L_t). All inputs to h would obey this same bound, contradicting its large support cost. So the descent continues at threshold L_t.

Each descent protects a nonempty T(i,h) of cost at most P. In any finite sequence of descents these sets are held simultaneously just after the last donor, before its corresponding receiver. They belong to distinct donors and are disjoint there. Each contributes a site within the same aP consecutive columns, by periodicity. There is room for at most KaP such sites. Consequently no priority-q family can exceed L_(KaP+1). Applying the next-depth bound with that threshold gives Θ_q(P) = Θ_(q+1)(L_(KaP+1)). This is B84 §5 with the line cap in place of a global strip height.

Apply the result on the whole component with q=0 and P=1. All residual periods are bounded and then all support periods are bounded by §5. The actual payments of i→j are exactly T(i,j) intersected with S_j. A common positive multiple of all these bounded periods gives a fixed horizontal spacing G. Every straddling family contributes at least one held version in the same G consecutive columns, so there are at most KG such families at a cut. This contradicts §1 and completes the proposed proof.

## 7. Consequence for B92 at k = 4

For any fixed depth m ≥ 2, separation D ≥ 0 and margin L ≥ 1, write a for the maximum packing of pattern A alone (m aligned nested versions on one row or column, with the three L time margins and pairwise separations greater than D). Here let p count a maximum packing of four-arrow paths at R. Even without any initial cap, the capped result implies

    e + p + a ≥ c(R,m,D,L) T

for all sufficiently long recordings. Indeed, remove a maximum path packing and then a maximum A packing on the remainder. The hole count rises by at most 10p + 2ma. The remainder has no four-arrow path and admits ranks 0 through 3. By the existing Lean theorem line_occupancy in F63Nests.lean it meets the cap

    K = L + 4 (max(R,D)+1) L (m−1).

Apply the capped result with that fixed K. Thus the counting alternative at four ranks needs only the aligned nests, eliminating the extra grid alternative. Lean proves this as `four_nests`. It says nothing about arbitrary larger ranks.

## Relationship to the December 16 sources

The local source archive is Langton-Ant-Eventual-Translation-December-16.zip, SHA-256 7baeb82e933a4dcc767fb5a5008f55e7aa4adf89c3e36cca37e00674cf20da2b.

* The stationary construction follows B86 §§2–4, B91 §§2–3 and the B92 replay. The velocity shortcut above uses positive frequency of external calls and K. The line calculation is proof-checkpoint/F28_F29.md §1. The pure-source argument is C75 §4 in chronology/dec16c03_velocity.md.
* The compact prefix argument is chronology/A78b.md §1. The deep traffic argument is adapted from chronology/langton-dec16e107.md §§1–2. E107 §3 takes a spatial crop of a single role. The additional restriction here is to a growing ball of actual middle-rank neighbors, so missing external mates cost only the shell.
* The prepared-field and cost arguments adapt filtered-chain/dec16b_separator_B84.md §§1–5 and B88 §§3–4. The target is the residual branch specified by B93 §§1–3 and B93b §§1–2 in that same directory. No absence of B92 grids is assumed.
* The [Lean audit](../K4Audit.txt) checks the two-rank contradiction, disconnected recording bound, uniform width, period descent, and final finite theorems.
