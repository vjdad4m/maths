#!/usr/bin/env bash
# Use a built Mathlib checkout and the matching toolchain on PATH.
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
lean "${flags[@]}" -o "$work/BinaryReduction.olean" BinaryReduction.lean
lean "${flags[@]}" -o "$work/Connected.olean" Connected.lean
lean "${flags[@]}" -o "$work/Rectangular.olean" Rectangular.lean
lean "${flags[@]}" Boundary.lean
lean "${flags[@]}" -o "$work/Labelled.olean" Labelled.lean
lean "${flags[@]}" -o "$work/Prefix.olean" Prefix.lean
lean "${flags[@]}" -o "$work/Replay.olean" Replay.lean
lean "${flags[@]}" -o "$work/Split.olean" Split.lean
for n in 8 10; do
    python3 split_proof.py "$n" > "$work/Order$n.lean"
    (cd "$work" && lean "${flags[@]}" -o "Order$n.olean" "Order$n.lean")
done
lean "${flags[@]}" Orders.lean
