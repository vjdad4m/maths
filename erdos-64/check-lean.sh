#!/usr/bin/env bash
# Use a built Mathlib checkout and the matching toolchain on PATH.
set -euo pipefail
if (( $# > 1 )) || [[ $# -eq 1 && "$1" != --through12 && "$1" != --through14 ]]; then
    echo 'usage: ./check-lean.sh [--through12|--through14]' >&2
    exit 2
fi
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
build_order() {
    local n=$1
    PYTHONDONTWRITEBYTECODE=1 python3 split_twelve.py "$work" 7 "$n"
    (
        cd "$work"
        lean "${flags[@]}" -o "States$n.olean" "States$n.lean"
        pids=()
        for i in {0..6}; do
            lean "${flags[@]}" -o "Part${n}_$i.olean" "Part${n}_$i.lean" &
            pids+=("$!")
        done
        failed=0
        for pid in "${pids[@]}"; do
            wait "$pid" || failed=1
        done
        [[ "$failed" == 0 ]] || exit 1
        lean "${flags[@]}" -o "Order$n.olean" "Order$n.lean"
    )
}

if (( $# == 0 )); then
    lean "${flags[@]}" Orders.lean
else
    lean "${flags[@]}" -o "$work/Orders.olean" Orders.lean
    build_order 12
    lean "${flags[@]}" -o "$work/Twelve.olean" Twelve.lean
    if [[ $1 == --through14 ]]; then
        build_order 14
        lean "${flags[@]}" Fourteen.lean
    fi
fi
