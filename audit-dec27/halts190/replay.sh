#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp Past.lean "$out/"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|unsafe|native_decide|sorryAx|extern|implemented_by|set_option|axiom)([^[:alnum:]_]|$)' "$out/Past.lean"; then exit 1; fi
export LEAN_PATH="$out"
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true -R "$out" -o "$out/Past.olean" "$out/Past.lean" \
    > "$out/run.log" 2>&1; then cat "$out/run.log"; exit 1; fi
if grep -E 'sorryAx|error:|warning:' "$out/run.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")" -eq 20
diff -u expected.log "$out/run.log"
cat "$out/run.log"
