#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake build mathlib/+Cache.Requests:olean
  lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
fi
# The imports in the audits are the complete set of entry points.
targets=$(awk '/^import Langton\./{print $2}' {Board,Strip,Velocity}Audit.lean | sort -u)
lake build $targets
log=$(mktemp)
trap 'rm -f "$log"' EXIT
for suite in Board Strip Velocity; do
  file="${suite}Audit.lean"
  lake env lean --trust=0 "$file" | tee "$log"
  # Fail if a declaration is missing or any nonstandard axiom appears.
  awk -v expected="$(grep -c '^#print axioms ' "$file")" '
    /does not depend on any axioms/ { found++; next }
    /depends on axioms:/ {
      found++
      sub(/^.*depends on axioms: \[/,"")
      while ($0 !~ /\]$/) {
        if ((getline line) <= 0) { bad=1; break }
        $0=$0 line
      }
      sub(/\]$/,"")
      n = split($0,list,/,[[:space:]]*/)
      for (i = 1; i <= n; i++)
        if (list[i] !~ /^(propext|Classical\.choice|Quot\.sound)$/) {
          print "Unexpected axiom",list[i]; bad=1
        }
    }
    END { print found, "declarations audited in",suite
          if (!found || found != expected || bad) exit 1 }
  ' suite="$suite" "$log"
done
