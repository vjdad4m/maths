#!/usr/bin/env bash
# Run with MATHLIB pointing to an already built Mathlib v4.19.0 checkout.
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB:?set MATHLIB to a built Mathlib v4.19.0 checkout}"
export LEAN_PATH="$MATHLIB/.lake/build/lib/lean"
for dep in "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$dep"
done
lean --version
lean -j1 -DElab.async=false -DwarningAsError=true BinaryReduction.lean
