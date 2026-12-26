#!/usr/bin/env bash
# Clean build in a fresh folder, forbidden-word scan, axiom inspection, staged kernel replay.
# Needs Lean 4.26.0 and Python 3 on PATH. Use JOBS=1 if memory is short.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
wd=$(mktemp -d); trap 'rm -rf "$wd"' EXIT
cp "$here"/*.lean "$wd/"
python3 "$here/build.py" "$wd" --jobs "${JOBS:-2}" --replay
