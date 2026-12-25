#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
CXX=${CXX:-c++}
flags=(-std=c++17 -O3 -Wall -Wextra -pedantic)
"$CXX" "${flags[@]}" audit.cpp -o "$work/audit"
for n in 25 27; do
    "$CXX" "${flags[@]}" -DWIDTH=$n tour.cpp -o "$work/generate"
    "$work/generate" >"$work/seed$n.bin"
    "$work/audit" "$n" <"$work/seed$n.bin"
    if head -c 128 "$work/seed$n.bin" | "$work/audit" "$n" >/dev/null 2>&1; then
        echo 'Unexpected acceptance of truncated input' >&2
        exit 1
    fi
    python3 - "$work/seed$n.bin" <<'PY'
import sys,hashlib
from pathlib import Path
f=Path(sys.argv[1])
h=hashlib.sha256(f.read_bytes()).hexdigest()
print(f.name,h)
assert h=={'seed25.bin':'0af3fb98be73f09cff79d3b540d2a0c2e84d7fd40e980925310abba37eac2a30',
           'seed27.bin':'406ddf558c9e92eff69e744d9d29a77b057159ebc616dc86ba4ca0407252acbb'}[f.name]
PY
done
