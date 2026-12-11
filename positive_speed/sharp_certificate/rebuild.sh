#!/usr/bin/env bash
# Rebuild outside the checkout. Fail if any packed row differs.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
python3 -B generate.py "$tmp/raw"
python3 -B pack.py "$tmp/raw" "$tmp/data"
diff -qr data "$tmp/data"
python3 -B batches.py "$tmp/FiveKernel"
diff -qr ../Langton/FiveKernel "$tmp/FiveKernel"
shasum -a 256 -c SHA256SUMS
