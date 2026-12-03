#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "${1:?usage: bash check-six.sh /path/to/built/mathlib}" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$mathlib/.lake/build/lib/lean"
for dep in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$dep"
done
cd "$root"
declare -A done=()
check() {
  local m="$1" d
  if [[ -v "done[$m]" || ! -f "$m.lean" ]]; then return; fi
  while read -r _ d; do
    check "$d"
  done < <(grep -E '^import [[:alnum:]_.]+$' "$m.lean" || true)
  printf 'Checking %s\n' "$m"
  lean -j1 -DwarningAsError=true -o "$build/$m.olean" "$m.lean"
  done["$m"]=1
}
check DagSixFinite
