#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
unset PYTHONOPTIMIZE
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Aligned.lean; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dpp.fullNames=true Aligned.lean > "$out/Aligned.log" 2>&1; then cat "$out/Aligned.log"; exit 1; fi
if grep -E 'sorryAx|error:|warning:' "$out/Aligned.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/Aligned.log")" -eq 16
diff -u Aligned.log "$out/Aligned.log"
python3 -B count.py > "$out/count.log"
diff -u count.log "$out/count.log"
cat "$out/Aligned.log" "$out/count.log"
