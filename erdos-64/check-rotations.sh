#!/usr/bin/env bash
# Rebuild from source and test a positive control. See replay-rotations.sh for the searches.
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB:?set MATHLIB to an absolute path to a built Mathlib v4.19.0 checkout}"
pin=$(cat lean-toolchain)
version=$(lean --version)
echo "$version"
if [[ "$version" != "Lean (version ${pin##*:v},"* || "$(cat "$MATHLIB/lean-toolchain")" != "$pin" ]]; then
    echo "Expected $pin and a matching Mathlib checkout" >&2
    exit 2
fi
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:$MATHLIB/.lake/build/lib/lean"
for dep in "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dep"
done
flags=(-j1 -DElab.async=false -DwarningAsError=true)
for mod in BinaryReduction Connected ClawFree Chords Ears Ports; do
    lean "${flags[@]}" -o "$work/$mod.olean" "$mod.lean"
done
lean "${flags[@]}" Rotations.lean
python3 audit_endpoint.py
"${CXX:-g++}" -std=c++17 -O2 -Wall -Wextra -Werror rotation_controls.cpp -o "$work/control"
"$work/control"
