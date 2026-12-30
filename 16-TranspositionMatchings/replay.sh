set -eu
unset PYTHONOPTIMIZE
bash verify.sh
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
g++ -O3 -std=c++17 star-check.cpp -o "$t/check"
"$t/check"
python3 star-cover.py
python3 routing-check.py
