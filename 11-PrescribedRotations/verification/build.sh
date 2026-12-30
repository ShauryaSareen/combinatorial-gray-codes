#!/usr/bin/env bash
# Only source files and the explicit order are copied to the fresh build.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p ../logs
logdir="$(cd ../logs && pwd)"
temp="$(mktemp -d)"
trap 'rm -rf "$temp"' EXIT
cp lean/*.lean lean/order.txt lean/lean-toolchain "$temp/"
cd "$temp"
export LEAN_PATH=.
export LC_ALL=C.UTF-8
{
  lean --version
  lean --version | grep -q 'version 4.26.0,'
  if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|partial)\b' *.lean | grep -vE '(^Replay.lean|:--|:/-)'; then
    echo "Source scan requires inspection." >&2
    exit 1
  fi
  echo "Passed source scan"
  while read -r module; do
    echo "Compiling $module"
    lean -j1 -o "$module.olean" "$module.lean"
  done < order.txt
} | tee "$logdir/build.txt"
lean -j1 Inspect.lean | tee "$logdir/axioms.txt"
lean -j1 --run Replay.lean | tee "$logdir/replay.txt"
