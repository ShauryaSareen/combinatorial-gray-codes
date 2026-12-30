#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lean --version | grep -q 'version 4.26.0' || { echo "Expected Lean 4.26.0"; exit 1; }
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out"
files=(Alignment Model Gray States Walk Repair Coverage Packing Lower Theorem8 Line Rectangle Gap Deletion Batches Insertion Hit Finite Greedy HittingBound Weight OneWindow TileBounds Enclosure Compute Theorem9 RealLimit Bridge)
for file in "${files[@]}"; do
  echo "Checking $file.lean"
  lean -t 0 -DwarningAsError=true -o "$out/$file.olean" "$file.lean" | tee "$out/$file.log"
done
if grep -E 'sorryAx|ofReduceBool|ofReduceNat' "$out"/*.log; then exit 1; fi
echo "Clean build passed for ${#files[@]} modules."
lean -o "$out/Foundation08.olean" Foundation08.lean
for f in "$out"/*.olean; do
  m=$(basename "$f" .olean)
  if [ "$m" = Foundation08 ]; then continue; fi
  mapfile -t deps < <(awk '$1=="import" && $2!="Std"{print $2}' "$m.lean")
  lean --run Replay08.lean "$m" "${deps[@]}" >"$out/$m.replay" 2>&1 || { head "$out/$m.replay"; exit 1; }
  if grep -q PANIC "$out/$m.replay"; then head "$out/$m.replay";exit 1; fi
  cat "$out/$m.replay"
done
echo "Module-wise kernel replay passed"
