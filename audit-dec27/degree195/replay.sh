#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Sharp.lean; then exit 1; fi
if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true Sharp.lean > "$out/actual.log" 2>&1; then cat "$out/actual.log"; exit 1; fi
if grep -E 'sorryAx|warning:|error:' "$out/actual.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/actual.log")" -eq 4
diff -u expected.log "$out/actual.log"
python3 -B direct.py > "$out/direct.log"
diff -u direct.log "$out/direct.log"
cat "$out/actual.log" "$out/direct.log"
