#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cp c.py reps.py good.py fast.cpp "$t/"
cd "$t"
unset PYTHONOPTIMIZE
python3 reps.py
g++ -std=c++17 -O3 -Wall -Wextra fast.cpp -o verify
./verify < reps > fast.log
python3 good.py
