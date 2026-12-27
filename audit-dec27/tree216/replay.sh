#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Sharp.lean; then exit 1; fi
if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true Sharp.lean > "$out" 2>&1; then cat "$out"; exit 1; fi
if grep -E 'sorryAx|error:|warning:' "$out"; then cat "$out"; exit 1; fi
test "$(grep -c 'does not depend on any axioms' "$out")" -eq 10
diff -u expected.log "$out"
cat "$out"
