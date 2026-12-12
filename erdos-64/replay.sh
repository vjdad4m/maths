#!/usr/bin/env bash
# Rebuild from source, compare small labelled sets, and verify every result row.
set -euo pipefail
cd "$(dirname "$0")"
target=${1:-32}
case "$target" in
  32|34) ;;
  *) echo 'usage: ./replay.sh [32|34]' >&2; exit 2 ;;
esac
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
"${CXX:-g++}" -std=c++17 -O3 -march=native -fopenmp -Wall -Wextra -Werror induced.cpp -o "$work/induced"
python3 audit.py "$work/induced"
"$work/induced" "$target" 16 | tee "$work/result"
python3 - "$target" "$work/result" <<'PY'
import pathlib
import sys

target = int(sys.argv[1])
lines = pathlib.Path(sys.argv[2]).read_text().splitlines()
if not lines[0].startswith(f"through={target} cap=16 plain=0 jobs="):
    raise SystemExit("Wrong search parameters")
expected = [f"n={n} hits=0" for n in range(4, target+1, 2)]
if lines[1:-1] != expected or not lines[-1].startswith("nodes="):
    raise SystemExit("Incomplete traversal or survivor found")
print(f"All even orders from 4 through {target} completed with no hits.")
PY
if [[ "$target" == 32 || -e "results-$target.txt" ]]; then
    diff -u "results-$target.txt" "$work/result"
fi
