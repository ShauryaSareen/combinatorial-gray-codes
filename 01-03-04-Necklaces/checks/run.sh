#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for t in boundary stress independent bands cycles; do
 case "$t" in
   independent) python3 sample.py ;;
   cycles) python3 cycle_lift.py ;;
   *) python3 "$t.py" ;;
 esac > "$tmp/$t.txt"
 diff -u "../logs/$t.txt" "$tmp/$t.txt"
 echo "Matched $t"
done
