set -eu
unset PYTHONOPTIMIZE
python3 ./alphabet.py
python3 ./test_window.py
python3 lags.py
