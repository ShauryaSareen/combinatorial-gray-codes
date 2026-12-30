#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798588800
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error main.tex; done
if grep -E 'Overfull|undefined (references|citations)|Citation .* undefined|Reference .* undefined' main.log; then exit 1; fi
