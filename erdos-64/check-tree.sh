#!/usr/bin/env bash
# Prescribed simple cycle theorem at doubly logarithmic girth. Require the repository Lean and Mathlib pins.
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
for module in WalkEnergy WalkCollisions WalkSurvival WalkDarts WalkScales \
    TreePolynomials TreeProfiles TreeSurplus TreeGraph TreeCycles \
    TreeSpectral TreeLadder TreeStars TreeWalks; do
    lean "${flags[@]}" -o "$work/$module.olean" "$module.lean"
done
