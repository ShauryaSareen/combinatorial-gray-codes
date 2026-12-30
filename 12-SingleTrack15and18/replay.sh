set -eu
unset PYTHONOPTIMIZE
python3 ./checks/arithmetic.py
python3 ./checks/cycles.py
python3 checks/link.py
