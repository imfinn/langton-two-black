# Diagonal confinement and exact strip widths

[Illustrated guide](https://imfinn.github.io/langton-ant/strips/) · [Lean audit](StripAudit.lean) · [Audit output](StripAudit.txt) · [Related velocity and annulus results](VELOCITY.md)

For the full head trajectory, choose one coordinate $u=x+y$ or $u=x-y$,
an integer center $s$ and a natural half-width $w$. The predicate
`FitsDiagonalStrip c w` asks whether some such choice satisfies
$|u-s|\le w$ at **every** time, including the launch. Half-widths are in
coordinate units.

## Two exact calculations

* [The blank orbit](Langton/ZeroDiameter.lean) with initial heading north
  reaches $x-y=-34$ at time 9,922 and $x-y=48$ at time 8,918. It stays
  between these levels forever. From time 10,095 the 104-step shift
  $(-2,-2)$ preserves $x-y$ and makes the other coordinate unbounded.
  The least half-width is **41**, attained at center 7. Diameter zero
  also allows a single black cell under the ant. One update then leaves
  a blank board, and checking the launch and symmetries gives the same
  upper bound for the class.
* [The delayed turn](Langton/DelayedTurnWidth.lean) starts with the
  [15-cell highway seed](Langton/StripCounterexample.lean) and one black
  square at $(2j+2,2j)$ for $j\ge2$. After $104j$ steps the ant is at
  $(2j,2j)$. It then follows a translated copy of the reference turn
  for $j=2$. The outgoing drift $(-2,2)$ every 104 moves makes $x-y$
  unbounded. The full range of $x+y$ runs from $-6$ to $4j+11$.
  The ant visits those endpoints at times 54 and $104j+545$.
  A center of $2j+2$ works with half-width **$2j+9$**, and no smaller
  integer half-width covers both endpoints.

`delayedTurn_strip_width_iff` gives the second equivalence with $j=k+2$.
The finite replay checks the complete turn and one outgoing period.
The bound for every later time follows from exact translation. Agreement
on the forward half-plane transfers the reference turn to every $j$.
These seeds alone exclude a common strip width for all seeds with at most
sixteen black cells.

## Diameter and computability

[Seed diameter](Langton/SeedDiameter.lean) is the maximum sup-norm distance
between any two sites among the black cells **and the starting square**.
After translation, a seed of diameter at most $D$ fits in a square with
$D+1$ lattice sites on each side. There are
$4(D+1)^2 2^{(D+1)^2}$ labels there, including all headings.

Write $B(D)$ for `diameterWidthBound D`, the maximum of the least
half-widths over **confined** seeds of diameter at most $D$. It is
monotone. The delayed-turn seed has diameter exactly $2j+5$, so
$B(2j+5)\ge 2j+9$. Together with the blank orbit this gives
**$B(0)=41$** and **$B(D)\ge\max(41,D+3)$** for every $D$.
See `diameterWidthBound_zero` and `diameterWidthBound_lower_all`.

For a finite label and a proposed width,
[`decideStripWidth`](Langton/DiameterComputability.lean) always terminates.
A failed finite prefix rules the width out. In the positive case a
[finite tail certificate](Langton/TailCertificate.lean) eventually
succeeds, leaving only the prefix and one period to check. Lean proves
termination and correctness, without a practical runtime guarantee.

An executable upper bound for $B$ would decide the existence of **any**
finite strip by testing just that width. Conversely, a decision procedure
for existence would allow one to compute $B(D)$ exactly by enumerating
the labels, retaining confined cases and finding their least widths.
The general computable bound and universal confinement questions remain open.

## From a clock to diagonal motion

[EscapeClock.lean](Langton/EscapeClock.lean) formalizes Hao Ke’s localized
clock from [*An Ant on the Clock*](https://doi.org/10.5281/zenodo.23675963)
and shows that even an infinite initial board leaves every square.
[ConfinementLower.lean](Langton/ConfinementLower.lean) constructs a different
finite seed for each $m$ staying within radius $3m+2$ through all times below
$2(m+1)(m+2)$. This prevents one linear exit estimate from covering all
seeds with a shared threshold.

At the first passage to radius $R$, let $O$ count moves starting outside a
chosen strip and $E$ count returns to it. With $K=3^{w+1}-2$, the clock gives

$$
\tau_R \le (3^w-1)(2R+1)(2w+1)+K+O+KE.
$$

For a finite seed, [StripSavings.lean](Langton/StripSavings.lean) proves that
the following conditions are equivalent.

1. For some fixed $w$ and positive integer $m$, the charge $O+KE$ is at
   most $(1-1/m)\tau_R$ at arbitrarily large radii. One diagonal
   orientation is fixed, and the center may vary with $R$.
2. A fixed strip of some width in that orientation contains the entire orbit.
3. A translating tail has nonzero drift parallel to that strip.

The charge bound gives a linear first-passage estimate along a subsequence,
hence [eventual translation](Langton/Escape.lean). If the drift crossed
the strip, each period phase could hit only finitely many levels in any
fixed-width strip, uniformly over centers. This would contradict the
required fraction of time inside. Parallel drift gives confinement by
finitely many positions, which in turn gives zero charge at that width.

## Recheck

From `positive_speed/` with Lean 4.19.0 and the pinned Mathlib dependency, run

```sh
lake exe cache get
lake build Langton.ZeroDiameter
lake env lean --trust=0 StripAudit.lean
```

The build includes all nine strip and clock modules. The [audit](StripAudit.txt)
lists the theorem dependencies, all drawn from `propext`, `Classical.choice`
and `Quot.sound`. The replay checks use Lean kernel reduction.
