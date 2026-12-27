#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Classes.lean; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dpp.fullNames=true Classes.lean >"$out/reports" 2>&1; then cat "$out/reports"; exit 1; fi
if grep -E 'sorryAx|error:|warning:' "$out/reports"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/reports")" -eq 12
diff -u Classes.log "$out/reports"
cat "$out/reports"
