# How quickly can Langton’s ant discover new squares?

**For any fixed finite seed, the number of distinct squares read in the first $n$ steps falls below $n/2$ by at least $\sqrt n/4$ up to an additive constant.** The Lean proof also gives a sharp finite bound, an equality example for every initial black stock, and a stronger restriction on an ant that translates.

At time $i$ the ant reads its current square, turns, flips the square and moves. Let $R(n)$ count distinct squares read at times $0,\ldots,n-1$. To include the landing position after $n$ moves, use $R(n+1)$. Among the $R(n)$ squares, let $W$ and $B$ count those initially white and initially black. Write $K$ for the total initial black stock when it is finite. All results concern the ordinary turn, flip and move rule in [Core.lean](Langton/Core.lean).

## Three bounds

| Scope | Lean theorem in `Langton.Discovery` | Conclusion |
| --- | --- | --- |
| Any starting board | [first_color_imbalance](Langton/Discovery.lean) | $2\lvert W-B\rvert\le n+7$ |
| Finite stock | [finite_discovery_bound](Langton/Discovery.lean) | $R(n)\le \lfloor(n+7)/2\rfloor+2K$ |
| Every $n$ on a finite seed | [sqrt_discovery_deficit](Langton/DiscoveryDeficit.lean) | $\sqrt n\le 2(n-2R(n))+169K+231$ |
| Fixed finite seed as $n$ grows | [discovery_deficit_rate](Langton/DiscoveryDeficit.lean) | $\liminf_{n\to\infty}(n-2R(n))/\sqrt n\ge 1/2$ |

Lean states the last row in the equivalent eventual form. For each $\varepsilon>0$, the ratio is at least $1/2-\varepsilon$ for all sufficiently large $n$. The bounds allow a discovery fraction approaching one half. They leave open whether any fixed finite seed attains that asymptotic rate.

## Why the finite constant is sharp

Start at the origin facing east. Place the $K$ black markers at $(0,2),(0,4),\ldots,(0,2K)$. At $n=8K+13$ the ant has read exactly $6K+10$ different squares, achieving the finite bound. This includes the empty seed with ten distinct squares in thirteen reads.

[DiscoverySharp.lean](Langton/DiscoverySharp.lean) proves the family by induction. An eight-step opening visits seven distinct squares. Each successive eight-step block consumes a marker, reuses two squares and adds six. The final five reads add three. The seed varies with $K$.

## How the two finite checks work

The signed bound follows the ten-read construction in the research notes *A sharp first-colour and physical range bound for the ordinary ant* and its independent six-label audit. Each label records the read colour and whether this is a first visit, an ordinary return or the first return to the starting square. A repeated site alternates colour. The parity of a site determines the axis of arrival, so a previous visit has only two possible incoming directions. Its incoming and outgoing neighbours constrain which squares can still be new. The first return to the starting square gets a separate label because the initial head had no incoming move.

[DiscoveryTrace.lean](Langton/DiscoveryTrace.lean) proves that actual trajectories pass these tests. [DiscoveryGraph.lean](Langton/DiscoveryGraph.lean) builds a table indexed by at most nine trailing labels and a flag recording that exceptional return. For both signs, the verifier checks that the bound at the next entry covers the updated score and that every bound is at most seven. [DiscoverySound.lean](Langton/DiscoverySound.lean) proves the induction for every table passing the verifier. Some abstract paths may be physically impossible. The proof needs only that every real path is included.

### Charging diagonal records

The second proof changes the argument in the archived *Independent physical square-root range deficit* note. That note uses a 14-read graph and an excursion analysis to obtain $1/\sqrt{40}$. Here a 13-read test charges diagonal records directly. It yields the larger coefficient $1/2$ in the same normalization. This comparison is with the supplied research notes and makes no claim of publication priority.

1. Use the four signed projections $\pm x\pm y$. If the fourth read in a window sets a strict record for any projection, all earlier positions lie below its level. A locally first old square must have been read before the window. Its earlier incoming and outgoing neighbours also lie below the record. [DiscoveryDeficitTrace.lean](Langton/DiscoveryDeficitTrace.lean) proves this necessary condition.
2. In a window without a new initial black square or the exceptional return, give the last read score $+2$ if new and $-2$ otherwise. Add one if the record test passes. [DiscoveryDeficitGraph.lean](Langton/DiscoveryDeficitGraph.lean) verifies a potential $p$ between zero and ten on 12-letter contexts. The score plus the charge plus the suffix potential is at most the prefix potential.
3. Put $Q=n-2R(n)$. Sliding the window pays for both ends of either diagonal span, since a single step expands a given span by at most one. Each of at most $K+1$ exceptional reads affects at most 13 windows. A cost of 13 per affected window covers the worst potential difference, score and record charge. Including the endpoints, [DiscoveryDeficitSpan.lean](Langton/DiscoveryDeficitSpan.lean) bounds each diagonal span by $b=60+2Q+169(K+1)$.
4. The coordinates $x+y$ and $x-y$ have the same parity. For each of at most $b+1$ first coordinates, the second takes at most $\lfloor b/2\rfloor+1$ values. Thus $2R(n)\le(b+1)(b+2)$. Since $Q\le b$, we have $n\le(b+2)^2$. [DiscoveryDeficit.lean](Langton/DiscoveryDeficit.lean) gives the finite square-root inequality and its asymptotic consequence.

## A restriction on every translating tail

Suppose the ant translates after time $t$ with period $P$ and nonzero drift $D$. Count the sites newly discovered in each complete period starting at $t$, excluding every site read before that period, including before $t$. [tail_discovery_bound](Langton/DiscoveryTranslator.lean) proves that this count eventually stabilizes at an integer $r$ and

$$
|D_x|+|D_y|\le 2(P-2r),\qquad 2r<P.
$$

When the clock starts at the onset, translating each new set back by $D$ injects it into the previous period’s new set. The counts decrease weakly and stabilize. The finite prefix can change only finitely many first visits. Applying the diagonal span estimate across arbitrarily many periods removes the additive constant. This improves the factor 47 in the archived Manhattan drift estimate to 2. It assumes translation and does not settle the highway conjecture.

## Reproduce and inspect

From this directory with the pinned Lean 4.19 toolchain and Mathlib dependencies, run

```sh
lake build Langton.Discovery
```

With dependencies already built, the ten-read certificate took about 10 minutes 27 seconds locally. The thirteen-read certificate took about 1 minute 45 seconds in a separate build that also checked two source modules. Cached rebuilds reuse both results. No external search program or data files are required.

The only compiled decisions are [potential_verified](Langton/DiscoveryCertificate.lean) and [prices_checked](Langton/DiscoveryDeficitCertificate.lean). The upper bounds therefore depend on Lean’s compiler-trust axiom `Lean.ofReduceBool` in addition to `propext`, `Classical.choice` and `Quot.sound`. The finite sharpness family and the deductions from arbitrary verified tables use only the three standard axioms. To inspect those dependencies, save the following as a Lean file and run it using `lake env lean`.

```lean
import Langton.Discovery
open Langton.Discovery

#print axioms imbalance_of_verifies
#print axioms first_color_imbalance
#print axioms discovery_bound_attained
#print axioms Deficit.square_bound_of_checks
#print axioms sqrt_discovery_deficit
#print axioms discovery_deficit_rate
#print axioms tail_discovery_bound
```
