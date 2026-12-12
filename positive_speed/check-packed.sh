#!/usr/bin/env bash
# Build the reflected stack, diagonal and amplification theorems and check the standard-axiom whitelist.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake build mathlib/+Cache.Requests:olean
  lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
fi
targets=$(awk '/^import Langton\./{print $2}' PackedAudit.lean)
lake build $targets
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean --trust=0 PackedAudit.lean | tee "$log"
python3 - "$log" <<'PY'
import pathlib, re, sys
text = pathlib.Path(sys.argv[1]).read_text()
audit = pathlib.Path("PackedAudit.lean").read_text()
declarations = re.findall(r"^#print axioms (.+)", audit, re.M)
text = re.sub(r"does not depend on any axioms", "depends on axioms: []", text)
results = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
if len(results) != len(declarations):
    sys.exit("Missing axiom reports")
for name, (full, raw) in zip(declarations, results):
    if not full.endswith("."+name):
        sys.exit(f"Unexpected declaration {full} for {name}")
    used = set(re.split(r",\s*", raw)) - {""}
    extra = used - {"propext", "Quot.sound", "Classical.choice"}
    if extra:
        sys.exit(f"Unexpected axiom(s) for {full}: {extra}")
print(f"Audited {len(results)} declarations. Only standard axioms used.")
PY
