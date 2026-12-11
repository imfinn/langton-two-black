# The five-row delay

> **Update.** The [quadratic theorem](../positive_speed/BOARDS.md) now gives both bounds on the five-row maximum. [Replay the new construction](https://imfinn.github.io/langton-ant/five-row-quadratic/). This directory preserves the original family with its distinct exit formula.

For every integer `n ≥ 2`, the explicit board in `FiveRow.initialMasks n` has five rows and width

```text
N(n) = 2(n² + 3n + 3).
```

The ant starts on row 1, facing east, in column `N(n)/2`. Rows and columns start at zero. It first leaves the rectangle to the north, on update

```text
T(n) = (112n³ + 240n² + 536n + 381) / 3,
```

at column `N(n)/2 + 2n + 3`. Each update turns left on black or right on white, flips the cell, and advances one square. The update that crosses the boundary is included.

At **every width N ≥ 26**, a five-row board keeps the ant inside until at least **c N√N updates**, where c = 1103/(41√41) ≈ 4.201455. Padding to the right preserves the trajectory up to its exit through the top. Width 41 attains the coefficient for this padding rule. The 26-column board receives 15 extra columns and still exits on update 1,103. In particular, no constant times width bounds all five-row exit times. This answers the fixed-height question in [section 5 of Etse’s MFCS paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/html/LIPIcs.MFCS.2026.49/LIPIcs.MFCS.2026.49.html).

## Check the proof

The package pins Lean and mathlib to v4.19.0. From a clone of this repository with [elan](https://github.com/leanprover/elan) installed, run

```sh
cd five_row
lake exe cache get
lake build
lake env lean Audit.lean
python3 five_row_certificate.py
```

Lake checks the six audited statements independently of Python. The audit prints their transitive axiom dependencies. The last command separately reruns the symbolic checker printed in Appendix A of the supplied proof companion, including its 47 parameterized interface checks and its direct simulations at n = 2 and n = 3. Run Python with assertions enabled.

## Read the formalization

| Statement | Meaning |
| --- | --- |
| `FiveRow.five_row_first_exit` | Exact first-exit time and pose of the explicit board for every n ≥ 2 |
| `FiveRow.first_exit_time_is_least` | T(n) is the least iteration of the one-cell update that places the head outside |
| `FiveRow.five_row_padded_lower_bound` | Uniform coefficient 1103/(41√41) for every N ≥ 26 |
| `FiveRow.padded_ratio_at_41` | The selected width-41 witness attains the coefficient exactly |
| `FiveRow.five_row_lower_bound` | Every width N ≥ 26 admits a witness taking at least N√N/4 updates |
| `FiveRow.five_row_superlinear` | For each real C and width threshold there is a valid board beyond the threshold taking more than C times its width |

The [main statements](FiveRow/Result.lean) use the [single-cell dynamics](FiveRow/Cell.lean). The [column words](FiveRow/Columns.lean) prescribe the order of arrivals and departures at each column. The [interface proofs](FiveRow/Interfaces.lean) match the crossing histories at every shared edge. The [chronological joining proof](FiveRow/Global.lean) shows that the ant executes all the visits, and the [bridge](FiveRow/Bridge.lean) identifies a complete visit with two ordinary updates and the terminal visit with one. The [word counts](FiveRow/Layout.lean) give the cubic by induction. The two exceptional boards have their own [kernel-checked traces](FiveRow/Examples.lean). The [padding and growth argument](FiveRow/Growth.lean) supplies witnesses between successive constructed widths.

[Illustrated page and interactive replay](https://imfinn.github.io/langton-two-black/five-row-delay/)
