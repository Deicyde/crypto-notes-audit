#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Cycle.lean; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dpp.fullNames=true Cycle.lean >"$out/Cycle.log" 2>&1; then cat "$out/Cycle.log"; exit 1; fi
if grep -E 'sorryAx|error:|warning:' "$out/Cycle.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/Cycle.log")" -eq 13
diff -u Cycle.log "$out/Cycle.log"
cat "$out/Cycle.log"
