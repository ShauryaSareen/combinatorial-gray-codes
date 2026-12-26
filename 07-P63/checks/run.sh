#!/usr/bin/env bash
# Supplementary Python checks (3.10+, standard library). They are not part of the Lean proof.
set -eu
cd "$(dirname "$0")"
python3 star.py 9
python3 lace_check.py
python3 check_symmetry.py
python3 twists.py
python3 direct.py 4 5 6 7
