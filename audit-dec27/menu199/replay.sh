#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Slack.lean; then exit 1; fi
elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false Slack.lean >"$out/reports" 2>&1 || { cat "$out/reports"; exit 1; }
if grep -E 'sorryAx|error:|warning:' "$out/reports"; then exit 1; fi
test "$(grep -c 'depends on axioms:' "$out/reports")" -eq 3
diff -u Slack.log "$out/reports"
python3 -B grid.py >"$out/finite"
diff -u grid.log "$out/finite"
cat "$out/reports" "$out/finite"
