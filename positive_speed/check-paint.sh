#!/usr/bin/env bash
# Build all five guides' proof entry points and check every axiom report.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
lake build Langton Langton.F63 Langton.B91Max Langton.B92 Langton.K4
logs=$(mktemp -d)
trap 'rm -rf "$logs"' EXIT
for suite in F63 B91 B92 K4; do
  lake env lean --trust=0 "${suite}Audit.lean" | tee "$logs/$suite"
  python3 - "$suite" "$logs/$suite" <<'PY'
from pathlib import Path
import re, sys

suite, path = sys.argv[1:]
expected = re.findall(r"^#print axioms (\S+)", Path(suite+"Audit.lean").read_text(), re.M)
raw = Path(path).read_text().replace("does not depend on any axioms", "depends on axioms: []")
actual = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw)
if not expected or len(actual) != len(expected):
    sys.exit(f"{suite} returned {len(actual)} axiom reports, expected {len(expected)}")
for name, (full, used) in zip(expected, actual):
    if full != name and not full.endswith("."+name):
        sys.exit(f"{suite} expected {name}, got {full}")
    extra = {s.strip() for s in used.split(",")} - {"", "propext", "Quot.sound", "Classical.choice"}
    if extra:
        sys.exit(f"Unexpected axioms for {full}: {extra}")
print(f"{suite} passed {len(actual)} axiom checks.")
PY
done
lake env lean --trust=0 --run K4Replay.lean 2>&1 | tee "$logs/replay"
grep -qx 'Kernel replay passed.' "$logs/replay"
if grep -q 'PANIC' "$logs/replay"; then exit 1; fi
