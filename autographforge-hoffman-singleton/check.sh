#!/usr/bin/env bash
# Run with Lean 4.33.1 in the environment of an already built matching Mathlib.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
spectra="$root/../autographforge-star-spectra"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
python3 "$root/generate-checks.py" "$work"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
declare -A done=()
check() {
  local m="$1" file p dep
  if [[ -v "done[$m]" ]]; then return; fi
  for p in "$root" "$spectra" "$work"; do
    if [[ -f "$p/$m.lean" ]]; then file="$p/$m.lean"; break; fi
  done
  if [[ -z "${file:-}" ]]; then return; fi
  while read -r _ dep; do
    check "$dep"
  done < <(grep -E '^import [[:alnum:]_.]+$' "$file" || true)
  printf 'Checking %s\n' "$m"
  lean -j1 -M 3500 -DwarningAsError=true --root="$(dirname "$file")" -o "$work/$m.olean" "$file"
  done["$m"]=1
}
check AutoGraphForge5015
