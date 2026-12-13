#!/usr/bin/env bash
# Reproduce one endpoint transcript. The elapsed times are not compared.
set -euo pipefail
cd "$(dirname "$0")"
case ${1:-} in
    fast) src=rotations.cpp ;;
    direct) src=rotations_direct.cpp ;;
    *) echo 'usage: ./replay-rotations.sh fast|direct' >&2; exit 2 ;;
esac
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
"${CXX:-g++}" -std=c++17 -O3 -march=native -Wall -Wextra -Werror "$src" -o "$work/search"
python3 rotation_orders.py "$work/search" "${JOBS:-7}" | tee "$work/run.txt"
cmp "rotation-$1.txt" "$work/run.txt"
awk 'NR>1 {s+=$2; if(d<$3)d=$3; r+=$4} END {print NR-1, "lengths,", s, "states, max depth", d, "survivors", r}' "$work/run.txt"
