#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp)
trap 'rm "$out"' EXIT
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by)([^[:alnum:]_]|$)' Local.lean; then exit 1; fi
if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true Local.lean >"$out" 2>&1; then
  cat "$out"
  exit 1
fi
if grep -Eq 'sorryAx|warning:|error:' "$out"; then cat "$out"; exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out")" -eq 9
diff -u expected.log "$out"
cat "$out"
