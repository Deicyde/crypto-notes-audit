#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Second.lean; then exit 1; fi
if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true Second.lean > "$out/actual.log" 2>&1; then cat "$out/actual.log"; exit 1; fi
if grep -E 'sorryAx|warning:|error:' "$out/actual.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/actual.log")" -eq 15
diff -u expected.log "$out/actual.log"
python3 -B spectrum.py > "$out/spectrum.log"
diff -u spectrum.log "$out/spectrum.log"
cat "$out/actual.log" "$out/spectrum.log"
