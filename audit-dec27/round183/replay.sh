#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' Rounding.lean; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true Rounding.lean > "$out/reports" 2>&1; then
    cat "$out/reports"
    exit 1
fi
if grep -E 'sorryAx|error:|warning:' "$out/reports"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/reports")" -eq 10
diff -u expected.log "$out/reports"
python3 -I -B check.py > "$out/finite"
diff -u expected-python.log "$out/finite"
cat "$out/reports"
