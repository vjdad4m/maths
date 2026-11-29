#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
export LEAN_PATH="$here:${LEAN_PATH:-}"
check() { lean -j1 -DwarningAsError=true --root="$here" -o "$1.olean" "$1.lean"; }
check Statement
check Core
for profile in triangle star; do
  for labels in 000 001 010 011 012; do
    python3 generate.py "$profile" --chunk 96 --labels "$labels"
    check "Kneser231319${profile^}${labels}Packed"
  done
done
check Lower
check Solution
