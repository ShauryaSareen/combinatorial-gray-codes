#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=.
# Compile the replay driver only. The kernel checks the stored Lean terms.
lean -j1 -c ReplaySingles.c ReplaySingles.lean
leanc -O1 -o replayNative ReplaySingles.c
for stage in core Fine15P{0..17} final; do
 echo "Starting $stage"
 subsets=(whole)
 driver=ReplayChunks.lean
 case "$stage" in
   Fine15P9|Fine15P1[0-1]) subsets=(other low high);driver=ReplayShards.lean ;;
   Fine15P1[2-7]) mapfile -t subsets < <(awk '/^theorem / {print $2}' "$stage.lean");driver=ReplaySingles.lean ;;
   final) driver=ReplaySingles.lean ;;
 esac
 for subset in "${subsets[@]}"; do
   file="$stage-$subset.replay"
   args=("$stage")
   if [ "$driver" != ReplayChunks.lean ];then args+=("$subset"); fi
   if [ "$driver" = ReplaySingles.lean ]; then
     ./replayNative "${args[@]}" >"$file" 2>&1 || { cat "$file"; exit 1; }
   else
     lean -j1 -s65536 --run "$driver" "${args[@]}" >"$file" 2>&1 || { cat "$file"; exit 1; }
   fi
   cat "$file"
   grep -q '^Lean kernel replay passed' "$file"
   if grep -iE 'panic|error:|sorryAx' "$file"; then exit 1; fi
 done
done
