#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -B verification/check.py >"$work/check"
diff -u verification/results.txt "$work/check"
python3 -B verification/cycles.py >"$work/cycles"
diff -u verification/cycles.txt "$work/cycles"
bash verification/lean/verify.sh >"$work/clean"
diff -u logs/clean.log "$work/clean"
tail -1 "$work/clean"
