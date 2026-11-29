#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if [[ ! -f lake-manifest.json ]]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
fi
# Interpret the pinned cache tool for compatibility with newer macOS loaders.
lake build mathlib/+Cache.Requests:olean
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
lake build
lake env lean Langton.lean
