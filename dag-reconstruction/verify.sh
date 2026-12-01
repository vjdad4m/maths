#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "${1:?pass the path to an already built Mathlib v4.33.1 checkout}" && pwd)"
export LEAN_PATH="$root:$mathlib/.lake/build/lib/lean"
for dep in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$dep"
done
cd "$root"
for m in DagPathSquare DagOrderedDeck DagPairSmall DagPathExtra DagPathMany DagPathDense DagUniversal DagDegreeDeck DagSourceLayer DagSourceTwins DagSourceTwinsTwo DagRecognize DagFiveBase DagFiveEval DagFiveMemo DagFiveData DagFiveBlocks{0..7} DagFiveFinite DagFourExact DagTwoTails DagTailIntersections; do
  lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
