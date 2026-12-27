#!/bin/sh
set -eu
: "${LEAN_PATH:?Use lake env with the pinned Shared.ProofSystems.FregeDepth available}"
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp "$here/Four.lean" "$out/"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$out/Four.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dpp.fullNames=true -R "$out" "$out/Four.lean" > "$out/Four.log" 2>&1; then cat "$out/Four.log"; exit 1; fi
if grep -E 'sorryAx|error:|warning:' "$out/Four.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/Four.log")" -eq 12
diff -u "$here/Four.log" "$out/Four.log"
cat "$out/Four.log"
