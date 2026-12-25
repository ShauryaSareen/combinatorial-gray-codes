#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp proof/*.lean proof/Makefile proof/lean-toolchain "$tmp/"
cd "$tmp"
export LEAN_PATH=.
lean --version | tee version
grep -Fq 'version 4.26.0,' version
if grep -Enw 'sorry|sorryAx|admit|native_decide|axiom|unsafe|partial' $(sed -n 's/^\([A-Za-z0-9_]*\)\.olean:.*/\1.lean/p' Makefile); then exit 1; fi
make -j1 -r all
test "$(find . -name '*.olean' | wc -l)" -eq 220
if grep -iE 'error:|PANIC|sorryAx' ./*.log; then exit 1; fi
lean -j1 -s65536 InspectExact.lean 2>&1 | tee audit
test "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' audit)" -eq 17
bash "$root/proof/replay.sh" 2>&1 | tee replay
if grep -iE 'error:|panic|sorryAx|Lean.trustCompiler|Lean.ofReduceBool' audit replay; then exit 1; fi
test "$(grep -c '^Lean kernel replay passed' replay)" = 56
python3 "$root/checks/replay_audit.py" replay
cp "$root/checks/Export.lean" .
lean -j1 --run Export.lean > board.txt
cmp board.txt "$root/checks/board.txt"
echo 'Build, axiom audit, kernel replay and regenerated board all passed.'
