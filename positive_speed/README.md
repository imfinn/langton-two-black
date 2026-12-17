# Langton’s ant, escape speed and eventual translation

[All illustrated results](https://imfinn.github.io/langton-ant/) · [Proof repository](../README.md)

## Paint lifetimes and crossings

The [four-rank theorem](K4.md) bounds every recording by its uncovered moves and disjoint four-arrow paths when live paint is capped on each row and column. Without a cap it adds only aligned nests. Earlier steps include the [observable paint and two-row results](F63.md), [nested pairs](B91.md) and [renewal grids](B92.md).

Run `./check-paint.sh` to build all five results, check the four axiom reports and replay the four-rank proof in a fresh Mathlib environment. The [illustrated collection](https://imfinn.github.io/langton-ant/#paint) includes interactive examples.

## Additional proofs in this package

| Guide | Main result |
|---|---|
| [Board bounds](BOARDS.md) | Quadratic maximum in five rows and cubic delays in a square |
| [Velocity and annuli](VELOCITY.md) | Rational limiting velocity for all finite seeds and a uniform annulus estimate for nontranslating ones |
| [Diagonal strips](STRIPS.md) | Exact half-widths, diameter bounds and confinement tests |

The [new first-exit proofs](GROWTH.md) give the exact five-row limit ½ and an exponential upper bound with base below 1.781 for squares. Run `./check-growth.sh` for their [axiom audit](GrowthAudit.txt).

Run `./check-extensions.sh` for the three earlier suites. The [board report](BoardAudit.txt), [velocity report](VelocityAudit.txt) and [strip report](StripAudit.txt) list the theorem statements and dependencies.

## Positive speed

For a finite initial seed of the ordinary ant, the following conditions are equivalent in Lean.

1. The ant eventually follows a translating trajectory.
2. Its upper escape speed is positive.
3. There is a positive integer A such that for arbitrarily large integer radii R, the ant gets at least R cells from its starting position within A R updates, in the maximum-coordinate distance.

The constant A may depend on the seed. A translating orbit reaches **every** positive integer radius within such a bound. Whether every finite seed satisfies these conditions is still open. The two equivalences and the original speed implication use only `propext`, `Classical.choice` and `Quot.sound`. [Equivalences](Langton/Escape.lean) · [Forward implication](Langton/Uniform.lean) · [Axiom audit](CHECKED.txt)

## Quantitative escape and related results

The [December proof guide](DECEMBER.md) gives the stronger escape bound, a finite passage test, a translating-period bound, [discovery estimates](DISCOVERY.md), a [36-word test](MARKERS.md) and a [three-cell family](WAVE.md). Run `./check-december.sh` for this extended suite. The original `./check.sh` and default target remain focused on the escape-speed equivalences.

## Source

The mathematical source is the uploaded `Langtons-Ant-Latest-Research-Wave-35(1).zip`,
inner archive `Langton-Chronology-Thirty-Waves-Core.zip`, especially:

* `integration/velocity_short_proof/README.md` (independent cardinal proof)
* `p15/g7_front_audit/README.md`
* `p16/g7_speed_cleanproof/README.md`
* `p16/g7_speed_adversary/REPORT.md`

The fixed-block accounting and elementary affine induction below simplify
those arguments.

## Exact scope

The theorem is for the two-color classical ant, black = turn left,
white = turn right, followed by flip and one unit of motion. A translating
trajectory is one whose head positions, incoming headings and read bits repeat
after a positive period, with a fixed nonzero spatial displacement. The period
and shift are existential, and the board can accumulate a wake.

`PositiveUpperEscape` is the signed-cardinal subsequence formulation of positive
upper asymptotic escape speed. On the square lattice it is equivalent to positive
limsup of displacement norm divided by time: use equivalence of norms and the
finite pigeonhole principle on the four signed coordinate directions. Lean
uses the signed-cardinal formulation. The window definitions require an upper
paint ceiling in the forward direction, which finite support supplies.

## Files and proof dependency ledger

| File / theorem | Status |
|---|---|
| `Langton/Core.lean`: microscopic state, motion, read/paint replay | Checked in Lean |
| `fresh_pump` | Checked for overlapping prefixes, including k>P |
| `Langton/Window.lean`: admissible ceiling, strict-record virginity, suffix front | Checked in Lean |
| `deep_block_flat` | Local fixed-block lemma checked in Lean |
| `RecordCountObligation` | Proved by [`record_count_proved`](Langton/RecordCount.lean) |
| `FixedBlockObligation` | Proved by [`fixed_block_proved`](Langton/FixedBlock.lean) |
| `Langton/Uniform.lean`: affine induction and uniform epsilon bound | Checked using the two counting estimates |
| `positive_speed_translates` | Checked for every finite seed with positive upper escape speed |
| `eventuallyTranslating_iff_positiveUpperEscape` | Equivalent conditions for a finite seed |
| `eventuallyTranslating_iff_linear_radius_times` | The equivalent seed-dependent radius bound |
| `Langton.lean` | Build entry point, theorem signature and axiom inspection commands |

## Build / validation

Use an installation of Elan with the pinned Lean toolchain and an internet
connection for Mathlib. From this directory:

```sh
./check.sh
```

The script uses the locked Mathlib revision and runs its cache client through
`lean --run`. This avoids the native helper’s loader error on the macOS
verification machine. It then runs `lake build` and
`lake env lean Langton.lean`. The `#check` output shows the theorem signature,
and `#print axioms` lists the logical axioms of the two counts and the final theorem.
[Lean loader issue](https://github.com/leanprover/lean4/issues/7917)

The checked theorem instantiates the asymptotic argument with the two proved
counts.

```lean
theorem positive_speed_translates
    (c : State) (hfin : FiniteInk c) (hfast : PositiveUpperEscape c) :
    EventuallyTranslating c :=
  positive_speed_translates_of_counts record_count_proved fixed_block_proved c hfin hfast
```

## Mathematical proof roadmap

### 1. Native pump

Let two strict fresh records be t and u=t+P. At each such record the entire
forward closed half-plane is white, because the running ceiling includes all
initial black cells and every previous head position. Let the incoming headings
and the next k read bits agree, after rooting each trajectory at its head.
If all the departures at offsets k through k+P-1 from the first record are
in its own virgin half-plane, then every subsequent departure agrees in the two
rooted histories. Indeed matching normalized positions ensure that equal
baseline colors have been toggled equally often. After offset k+P, the shift
identity and induction ensure that every current position is further forward
than the position P updates earlier. This works for overlapping prefixes k>P.
The nonzero shift is certified by the strictly increasing record heights.
Thus the native orbit translates. `fresh_pump` encodes this proof.

### 2. Finite record count along a cardinal direction

Write q(t) for the signed integer coordinate, H(t) for the running record above
an admissible initial ceiling F, R=H(n)-F, and V for the number of backwards
unit steps among updates 0,...,n-1 whose arrival has depth at least b below H.
We need the following (multiplied by k in Lean to avoid division):

    R <= b + k + b*n/k + 4*2^k + V.

Consider the integer record levels j=F+1,...,H(n)-b. Their first hitting times
are t_j. If R<b, the inequality is immediate. Otherwise discard:

* at most k levels whose next k reads are not complete by time n;
* at most b*n/k levels for which t_(j+b)-t_j>k;
* at most 4*2^k remaining levels whose departures at times t_j+k through n-1
  stay on or forward of j (call these clean).

For the slow levels, charge the first k clocks after reaching j to the pairs
(clock, j modulo b). If two slow levels have the same residue, they differ by
at least b. The earlier level's k clocks end before the later level is reached,
so all charged pairs are distinct. The pairs range over n clocks and b residues,
giving the bound k times the number of slow levels <= b*n.

For the clean levels, use the incoming heading and next k reads as a label.
Two equal labels force a translating tail by `fresh_pump`. The earlier record
stays forward throughout the interval the pump needs. Thus in a nontranslator
there is at most one clean record per label, with 4*2^k possible labels.

Each other level j reaches j+b by time t_j+k and has a later departure below
j. An intervening backward crossing j -> j-1 ends at depth >= b+1.
Assign this step to j. Distinct integer levels have distinct crossings.
This injects all remaining levels into the deep step set. Add the at most b
levels in the omitted top band. Lean combines the four cardinality bounds in
natural-number arithmetic before casting the estimate to ℝ.
[`record_count_proved`](Langton/RecordCount.lean)

### 3. Fixed-block estimate

Assume a uniform bound D*gain(w,N)<=A*N for every actual nontranslator window
of length N, where N>0, A>=0, D>0. Choose b>N. Divide an arbitrary n-update
window into full consecutive blocks of length N and a final remainder of
length less than N.

**Local lemma:** Any of these blocks containing a head of drawdown >= b has
zero gain. To see this, if a block [u,v] has positive gain, its maximum H(v)
is attained by a head at some j in (u,v]. At a deep arrival time t in [u,v],
H(v)>=H(t)>=q(t)+b. Hence q(j)-q(t)>=b, contradicting the unit-step bound
|q(j)-q(t)|<=|j-t|<=N<b. This proves `deep_block_flat`.

In particular a block containing any charged backwards update has zero gain.
Count each update in the block containing that update (arrival may lie on its
right endpoint). The union of all such blocks contains all V charged updates.
The full blocks with positive gain have total length at most n-V. On each such
block use the actual suffix state and inherited ceiling, not a reset board or
spliced trajectory. The remainder contributes at most N even if it is not
flat. Sum the gains using telescoping H differences. Thus

    D*R <= A*(n-V)+D*N.

Lean applies `deep_block_flat` to each full block and proves that both gain
and the number of deep steps add when splitting a trajectory at an actual
suffix. Induction over the remaining length handles the full blocks and the
final remainder. [`fixed_block_proved`](Langton/FixedBlock.lean)

### 4. Elementary uniform contraction

We can avoid all limsup, Fekete and supremum machinery. Let R=R(w,n) and prove
by induction on the integer m>=2 that there exists a finite constant C_m such
that

    m*R <= 2*n + C_m

uniformly over actual nontranslating windows. Base m=2 follows from R<=n.
Assume the bound for m. Put D=2*m-1 and choose a positive integer N with
D*C_m<=2*N. The prior bound implies D*R(w,N)<=4*N for every window. Choose
b=N+1 and k=2*(m+1)*b, and set E=b+k+4*2^k.

The two finite lemmas give

    D*R <= 4*(n-V)+D*N
    2*(m+1)*R <= 2*(m+1)*(V+E)+n.

Multiply the first by m+1 and the second by 2 and add. Then

    (2*m+3)*(m+1)*R <= 2*(2*m+3)*n + (m+1)*(4*E+D*N).

The rightmost expression independent of n is nonnegative; using it itself
as C_(m+1) (without dividing) is a valid, conservative next bound. This
establishes the induction.

For any epsilon>0 choose m>3/epsilon and then n>=C_m. It follows that
R<=epsilon*n, uniformly over all these windows. Any finite starting board has
an admissible signed cardinal ceiling F. If a positive upper speed along that
axis occurred on an unbounded sequence, the constant F-q(0) would be negligible,
contradicting the uniform bound with epsilon chosen less than that speed.
[`positive_speed_translates`](Langton/Uniform.lean)
