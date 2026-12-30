set -eu
unset PYTHONOPTIMIZE
python3 ./endpoints.py
python3 ./folded_check.py
python3 ./folded_endpoints.py
python3 ./regular_check.py
python3 deletions.py
