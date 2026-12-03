# Two black cells reach the exact standard highway

For any placement of at most two black cells on an otherwise white grid, and any starting position and heading, Langton’s ant eventually follows the standard 104-step highway. A single choice of phase, quarter-turn rotation and translation matches the trajectory at every step from the witnessed onset. The least eventual translating period is 104.

The [combined theorem](ExactTwoBlack.lean) uses [Theorem A](../lean/TwoBlack/Main.lean) to obtain a permanent 104-step recurrence and the [shortest-highway classification](../shortest_highway/HighwayCertificate.lean) to identify its word. The [state conversion](ExactTwoBlack/Models.lean) proves that the two update rules agree step by step, including the colors read and written.

| Declaration in namespace `TwoBlack` | Conclusion |
| --- | --- |
| `exact_standard_highway` | The period certificate and exact standard position, heading and read sequence hold from one onset. |
| `exact_standard_word` | Every later color agrees with the explicit 104-bit blank-highway word at one cyclic phase. |
| `least_eventual_translating_period` | Period 104 occurs; every translating period at any onset is at least 104. |

## Reproduce the proof

This package uses Lean 4.36.0. Lake compiles the original `../lean/TwoBlack` sources into this package’s own build directory and imports the shortest-highway project as a local dependency. The standalone two-black project still selects its original Lean 4.30.0 toolchain.

From a fresh repository clone, with elan, Python 3 and a C++17 compiler available, run

```sh
(cd shortest_highway && python3 kernel_cert/regenerate.py)
cd exact_two_black
lake build
lake env lean Audit.lean
lake env leanchecker -v ExactTwoBlack
```

Regeneration produces the certificate source files omitted from the compact Git repository. A first build checks the large period census and recompiles the two-black native computations. Existing compatible shortest-highway build products in the same checkout can be reused. The [census guide](../shortest_highway/kernel_cert/README.md) describes the generated data. The combined verification reused the existing Lean 4.36 census build after comparing all 11,737 generated Lean source files byte for byte with the [full shortest-highway release archive](https://github.com/imfinn/langton-two-black/releases/download/shortest-highway-v0.1.0/Shortest-Highway-Kernel-Certificate.zip). Its SHA-256 matched GitHub’s published asset digest, `30a051c2d953beea82f0e32756ae3dda73d42f8aa77d9364d9cca20f0e257438`.

## Axiom audit

[Audit.lean](Audit.lean) checks that the combined theorem uses exactly the transitive axiom set of `TwoBlack.theoremA` in this build. The exact orbit, literal-word and least-period conclusions each use the same 64 axioms as Theorem A, comprising `propext`, `Classical.choice`, `Quot.sound` and its 61 generated native-computation axioms. The standard-word identification from a supplied permanent recurrence uses only the three standard axioms. A separate `leanchecker` invocation replays the combined declarations and state conversion against their imports. [Recorded output](Audit.txt) · [Original two-black trust model](../TRUST.md)
