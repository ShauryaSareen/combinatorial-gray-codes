#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.26.0,'
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp *.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp"
lean -o BaseStd.olean BaseStd.lean
mods=(Partition Rigidity TwoTours FiniteTours Example Moves)
for m in "${mods[@]}"; do
 echo "Building $m"
 lean -t 0 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
lean -j1 --run Replay.lean "${mods[@]}" > audit 2>&1 || { head -30 audit;exit 1; }
if grep -q PANIC audit;then head -8 audit;exit 1;fi
cat audit
