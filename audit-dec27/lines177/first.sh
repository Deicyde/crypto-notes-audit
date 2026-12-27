#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' First.lean; then exit 1; fi
if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true First.lean > "$out" 2>&1; then cat "$out"; exit 1; fi
if grep -E 'sorryAx|warning:|error:' "$out"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out")" -eq 4
diff -u first.log "$out"
cat "$out"
