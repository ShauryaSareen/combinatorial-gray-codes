#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp *.lean lean-toolchain "$work"
cd "$work"
export LEAN_PATH="$work"
lean --version
for i in Base Table Schedule Fibre IngredientB Parallel Seed Assembly Small Ordinary; do
 echo "$i"
 lean -DwarningAsError=true -o "$i.olean" "$i.lean"
done
lean -DwarningAsError=true Verify.lean >check
cat check
if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' check;then exit 1;fi
lean --run Kernel.lean >log 2>&1 || { tail -20 log;exit 1; }
cat log
if grep -q PANIC log;then exit 1;fi
grep -q '^Lean kernel replay passed' log
