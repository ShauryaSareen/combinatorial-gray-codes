#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp *.lean lean-toolchain "$work"
cd "$work"
export LEAN_PATH="$work"
lean --version
lean --version | grep -q "version 4.26.0,"
for i in Base Order Cuts Gap Original Finite Prime Separation Surgery Span OddCube OddTies Fixed Channels Rings Tour Pairs Suffix Halves Index Even Tally Obstruction Classification Coordinates Normal Cycles Naming Involution OddCycle SmallCycles DoublePaths General Square Tagged Wider TwoChanges Neckties; do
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
