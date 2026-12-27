#!/bin/sh
set -eu
cd "$(dirname "$0")"
old=${1:-../../model-quantifiers}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
unset PYTHONOPTIMIZE
for src in "$old/Starts" Scale; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$src.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true "$src.lean" >"$out/run" 2>&1; then cat "$out/run"; exit 1; fi
  if grep -E 'sorryAx|error:|warning:' "$out/run"; then exit 1; fi
  diff -u "$src.log" "$out/run"
  cat "$out/run"
done
for check in letters sizes; do
  python3 -B "$old/$check.py" >"$out/run"
  diff -u "$old/$check.log" "$out/run"
  cat "$out/run"
done
