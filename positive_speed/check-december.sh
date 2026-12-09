#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# The initial setup uses the same toolchain, manifest and cache as the
# original escape-speed proof. Reuse an existing mathlib build if present.
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  ./check.sh
fi

lean --version
lake build Langton Langton.December
lake env lean DecemberAudit.lean
