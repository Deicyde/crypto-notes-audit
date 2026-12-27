#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option)([^[:alnum:]_]|$)' Sample.lean; then exit 1; fi
if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dpp.fullNames=true Sample.lean > "$out/lean.log" 2>&1; then cat "$out/lean.log"; exit 1; fi
if grep -E 'sorryAx|error:|warning:' "$out/lean.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/lean.log")" -eq 15
diff -u expected.log "$out/lean.log"
python3 -B exact.py > "$out/exact.log"
diff -u exact.log "$out/exact.log"
cat "$out/lean.log" "$out/exact.log"
