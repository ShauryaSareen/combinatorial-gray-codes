#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.26.0,'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -R lean/. "$work/"
cd "$work"
export LEAN_PATH="$work"
{ echo 'all: Plain.olean Foundation06.olean'
  for f in *.lean Row/*.lean; do
    deps=$(sed -n 's/^import //p' "$f" | tr ' .' '\n/' | grep -vE '^(Std|Lean|)$' | sed 's|$|.olean|' | tr '\n' ' ' || true)
    printf '%s.olean: %s %s\n\tlean -j1 -DwarningAsError=true -o %s.olean %s\n' "${f%.lean}" "$f" "$deps" "${f%.lean}" "$f"
  done
} > Makefile
make -j"${JOBS:-4}" | tee build.log
if grep -E 'sorryAx|ofReduce|trustCompiler|PANIC' build.log; then exit 1; fi
lean -j1 --run Kernel.lean Plain | tee kernel.log
grep -q '^Replay passed' kernel.log
