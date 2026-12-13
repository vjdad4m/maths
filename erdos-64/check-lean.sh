#!/usr/bin/env bash
# Use a built Mathlib checkout and the matching toolchain on PATH.
set -euo pipefail
mode=${1:-}
if (( $# > 1 )) || [[ -n $mode && ! $mode =~ ^--through(12|14|16)$ ]]; then
    echo 'usage: ./check-lean.sh [--through12|--through14|--through16]' >&2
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
# Compile a group of independent modules, then wait before importing them.
parallel_modules() {
    local prefix=$1 i pid failed=0
    local -a pids=()
    for i in {0..6}; do
        lean "${flags[@]}" -o "${prefix}_$i.olean" "${prefix}_$i.lean" &
        pids+=("$!")
    done
    for pid in "${pids[@]}"; do
        wait "$pid" || failed=1
    done
    [[ "$failed" == 0 ]]
}

build_order() {
    local n=$1 d
    if [[ $mode == --through16 ]]; then
        python3 split_dag.py "$work" "$n" 7
        (
            cd "$work"
            lean "${flags[@]}" -o "Shared$n.olean" "Shared$n.lean"
            parallel_modules "Batch$n"
            lean "${flags[@]}" -o "Basis$n.olean" "Basis$n.lean"
            for ((d=n; d>=8; d--)); do
                if [[ -f Layer${n}_${d}_0.lean ]]; then
                    parallel_modules "Layer${n}_$d"
                fi
            done
        )
    else
        python3 split_twelve.py "$work" 7 "$n"
        (
            cd "$work"
            lean "${flags[@]}" -o "States$n.olean" "States$n.lean"
            parallel_modules "Part$n"
        )
    fi
    (cd "$work" && lean "${flags[@]}" -o "Order$n.olean" "Order$n.lean")
}

export PYTHONDONTWRITEBYTECODE=1
extra=()
if [[ $mode == --through16 ]]; then
    lean "${flags[@]}" -o "$work/Conflict.olean" Conflict.lean
    lean "${flags[@]}" -o "$work/Transfer.olean" Transfer.lean
    lean "${flags[@]}" Controls.lean
    extra=(--compact)
fi
for n in 8 10; do
    python3 split_proof.py "$n" "${extra[@]}" > "$work/Order$n.lean"
    (cd "$work" && lean "${flags[@]}" -o "Order$n.olean" "Order$n.lean")
done
lean "${flags[@]}" -o "$work/Orders.olean" Orders.lean
if [[ -n $mode ]]; then
    build_order 12
    lean "${flags[@]}" -o "$work/Twelve.olean" Twelve.lean
fi
if [[ $mode == --through14 || $mode == --through16 ]]; then
    build_order 14
    lean "${flags[@]}" -o "$work/Fourteen.olean" Fourteen.lean
fi
if [[ $mode == --through16 ]]; then
    build_order 16
    lean "${flags[@]}" Sixteen.lean
fi
