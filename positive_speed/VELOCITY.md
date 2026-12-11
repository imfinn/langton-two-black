# Average velocity and first-passage times

[Illustrated velocity theorem](https://imfinn.github.io/langton-ant/velocity/) · [Square annuli](https://imfinn.github.io/langton-ant/annuli/) · [Lean statements](Langton/Velocity/Bridge.lean) · [Audit output](VelocityAudit.txt)

Start Langton’s ant at any square, in any heading, with finitely many black
squares. Write $p_n$ for its position after $n$ steps. A translating tail has
period $P>0$ and displacement $d\ne0$. Once the tail starts, positions shift by
$d$ every $P$ moves, while headings and read colours repeat. Old ink may remain
behind the ant.

## The limiting vector

[Bridge.lean](Langton/Velocity/Bridge.lean) proves the following results for
the same `Langton.State` used in the [positive-speed project](README.md).

* `Langton.rational_velocity` proves convergence of the pair
  $(p_n-p_0)/n$ in $\mathbb R^2$ to a point of $\mathbb Q^2$ for every finite seed.
* `Langton.meanVelocity_of_translatesFrom` identifies the limit as $d/P$
  for any translating tail. Here finite initial support is unnecessary.
* `Langton.meanVelocity_of_nontranslator` gives the zero vector for every
  finite seed without a translating tail.

For a translating tail the difference $P(p_n-p_0)-nd$ is eventually periodic,
so its norm stays bounded. Division by $nP$ gives the limit. In the other case
the [speed theorem](Langton/Velocity/RealSpeed.lean) makes the sup-norm
displacement divided by time tend to zero. This controls both coordinates
even if the direction keeps changing. The argument leaves open whether the
second case occurs for a finite seed.

## How slowly would a nontranslator cross square annuli?

Use $\tau(r)=\min\{n:\|p_n-p_0\|_\infty\ge r\}$. The
[square escape clock](Langton/EscapeClock.lean) proves every such time exists.
The next two results assume finite initial support and no translating tail.

* `Langton.firstRadiusTime_annuli_uniform` supplies a single radius $R$
  such that for **every** $r\ge R$ and all natural $k,d$ with
  $d\ge\mathrm{cutoff}(k)$,
  $\tau(r+d)-\tau(r)\ge k d$. The cutoff depends only on $k$.
  The elapsed time includes returns inside radius $r$.
* `Langton.firstRadiusTime_annulus_ratio_tendsto` specializes to $d=r$
  and gives $(\tau(2r)-\tau(r))/r\to +\infty$.

The [window proof](Langton/Velocity/Window51.lean) initializes a square
around the head and all live ink. Its historical radius $H$ grows whenever
the head reaches a larger radius. For every starting time $a$ and window
length $n\ge\mathrm{cutoff}(k)$, `historical_square_window` gives
$k(H(a+n)-H(a))\le n$. The cutoff is the explicit recursive integer
$2k\,\mathrm{pilotLen}(4k)$. No practical size estimate is intended.

At the first visit to a sufficiently distant square, all current ink still
lies inside that square. Recenter at the launch and apply the box-crossing
bound. One step can increase the radius by at most one, so a width of at
least the cutoff guarantees enough elapsed steps to apply the window bound.
The [annulus argument](Langton/Velocity/Annular51.lean) retains independent
choices of inner radius and width. Subtracting two lower bounds for the
individual first-passage times would not give this conclusion.

## Recheck

Run from `positive_speed/` with the pinned Lean 4.19.0 toolchain and Mathlib.

```sh
lake exe cache get
lake build Langton.Velocity.Bridge
lake env lean --trust=0 VelocityAudit.lean
```

The [audit](VelocityAudit.lean) prints statements and dependencies of both
the underlying proofs and the exported theorems. Its results use only
`propext`, `Classical.choice`, and `Quot.sound`. The vector and window
modules use the namespace `Langton.Velocity` and a record representation
of cells. The bridge proves commutation with every run, translates finite
support and the tail condition, and identifies both first-passage clocks by
their defining minimum. It discharges the unboundedness premise in the
underlying window results.
