#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Distance.lean Block.lean; then
  exit 1
fi
for file in Distance.lean Block.lean; do
  if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true "$file" >>"$out/actual.log" 2>&1; then
    cat "$out/actual.log"
    exit 1
  fi
done
if grep -E 'sorryAx|error:|warning:' "$out/actual.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/actual.log")" -eq 10
diff -u expected.log "$out/actual.log"
cat "$out/actual.log"
