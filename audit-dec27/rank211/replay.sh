#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Branch.lean; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true Branch.lean > "$out" 2>&1; then cat "$out"; exit 1; fi
if grep -E 'sorryAx|warning:|error:' "$out"; then cat "$out"; exit 1; fi
test "$(grep -c 'depends on axioms:' "$out")" -eq 4
diff -u expected.log "$out"
cat "$out"
