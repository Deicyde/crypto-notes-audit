#!/bin/sh
set -eu
src=$(cd "${1:?supply a checkout containing the pinned commit}" && pwd)
cd "$(dirname "$0")"
: "${LEAN_PATH:?run under lake env in the note 17 project}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -B extract.py "$src" > "$out/Combined.lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$out/Combined.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -R "$out" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dpp.fullNames=true "$out/Combined.lean" >"$out/actual.log" 2>&1; then cat "$out/actual.log"; exit 1; fi
if grep -E 'sorryAx|error:|warning:' "$out/actual.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/actual.log")" -eq 28
diff -u expected.log "$out/actual.log"
cat "$out/actual.log"
