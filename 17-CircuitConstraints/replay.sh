set -eu
unset PYTHONOPTIMIZE
python3 ./test_gap.py
python3 local.py
python3 stress.py
python3 exhaustive.py
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
g++ -O3 -std=c++17 order8.cpp -o "$t/order8"
"$t/order8"
python3 tours.py
