#!/usr/bin/env bash
# Build the two first-exit developments and check the standard-axiom whitelist.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake build mathlib/+Cache.Requests:olean
  lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
fi
(cd sharp_certificate && shasum -a 256 -c SHA256SUMS)
targets=$(awk '/^import Langton\./{print $2}' GrowthAudit.lean)
lake build $targets
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean --trust=0 GrowthAudit.lean | tee "$log"
python3 - "$log" <<'PY'
import pathlib, re, sys
text = pathlib.Path(sys.argv[1]).read_text()
audit = pathlib.Path("GrowthAudit.lean").read_text()
declarations = re.findall(r"^#print axioms (.+)", audit, re.M)
results = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
if len(results) != len(declarations):
    sys.exit("Missing axiom reports")
for name, (full, raw) in zip(declarations, results):
    if not full.endswith("."+name):
        sys.exit(f"Unexpected declaration {full} for {name}")
    used = set(re.split(r",\s*", raw))
    extra = used - {"propext", "Quot.sound", "Classical.choice"}
    if extra:
        sys.exit(f"Unexpected axiom(s) for {full}: {extra}")
print(f"Audited {len(results)} declarations. Only standard axioms used.")
PY
