#!/usr/bin/env bash
# Independent of the bounded search. Require the same Lean and Mathlib pins.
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
lean "${flags[@]}" -o "$work/ClawFree.olean" ClawFree.lean
lean "${flags[@]}" Rings.lean
lean "${flags[@]}" Chords.lean
export PYTHONDONTWRITEBYTECODE=1
python3 audit_claw.py
python3 audit_rings.py
python3 audit_chords.py
