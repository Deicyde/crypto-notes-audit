#!/bin/sh
set -eu
source=$(cd "${1:?give a source checkout containing the audit revision}" && pwd)
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
unset PYTHONOPTIMIZE
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Threshold.lean; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true Threshold.lean >"$out/actual.log" 2>&1; then cat "$out/actual.log"; exit 1; fi
if grep -E 'sorryAx|error:|warning:' "$out/actual.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/actual.log")" -eq 15
diff -u expected.log "$out/actual.log"
python3 -B check.py "$source" >"$out/counts.log"
diff -u counts.log "$out/counts.log"
cat "$out/actual.log" "$out/counts.log"
