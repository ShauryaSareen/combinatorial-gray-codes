set -eu
unset PYTHONOPTIMIZE
python3 ./check.py
python3 ./independent_check.py
