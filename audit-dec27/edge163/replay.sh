#!/bin/sh
set -eu
repo=$(CDPATH='' cd -- "${1:?Pass the checkout containing the audited commit}" && pwd)
cd "$(dirname -- "$0")"
: "${LEAN_PATH:?Run in the pinned Mathlib environment}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
sh assemble.sh "$repo" "${2:-../..}" > "$out/All.lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|unsafe|native_decide|sorryAx|extern|implemented_by|set_option|axiom)([^[:alnum:]_]|$)' "$out/All.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -R "$out" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dpp.fullNames=true -DwarningAsError=true "$out/All.lean" > "$out/run.log" 2>&1; then
   cat "$out/run.log";exit 1
fi
if grep -E 'sorryAx|error:|warning:' "$out/run.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")" -eq 17
diff -u expected.log "$out/run.log"
cat "$out/run.log"
