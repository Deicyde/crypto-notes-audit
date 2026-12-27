#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?use lake env from note 17}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
sh assemble.sh >"$out/Joined.lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$out/Joined.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -R "$out" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dpp.fullNames=true "$out/Joined.lean" >"$out/actual.log" 2>&1; then cat "$out/actual.log"; exit 1; fi
if grep -E 'sorryAx|error:|warning:' "$out/actual.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/actual.log")" -eq 26
diff -u expected.log "$out/actual.log"
cat "$out/actual.log"
