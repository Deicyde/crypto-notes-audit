#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Incidence.lean; then exit 1; fi
if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true Incidence.lean > "$out/actual.log" 2>&1; then cat "$out/actual.log"; exit 1; fi
if grep -E 'sorryAx|error:|warning:' "$out/actual.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/actual.log")" -eq 9
diff -u expected.log "$out/actual.log"
python3 -B field.py > "$out/field.log"
diff -u field.log "$out/field.log"
cat "$out/actual.log" "$out/field.log"
