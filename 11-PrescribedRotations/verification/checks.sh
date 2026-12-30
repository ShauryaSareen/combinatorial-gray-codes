#!/usr/bin/env bash
# Recompute diagnostics and compare with the archived outputs.
set -euo pipefail
cd "$(dirname "$0")/.."
temp="$(mktemp -d)"
trap 'rm -rf "$temp"' EXIT
export OPENBLAS_NUM_THREADS=1
unset PYTHONOPTIMIZE
for test in pivots square paths faults; do
  python3 "verification/test_$test.py" > "$temp/$test.txt"
  diff -u "logs/$test.txt" "$temp/$test.txt"
  echo "Matched logs/$test.txt"
done
