#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for file in Separation.lean Pair.lean Selection.lean Alternation.lean; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option)([^[:alnum:]_]|$)' "$file"; then exit 1; fi
  if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true "$file" >>"$out/lean.log" 2>&1; then
    cat "$out/lean.log"
    exit 1
  fi
done
if grep -E 'sorryAx|error:|warning:' "$out/lean.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/lean.log")" -eq 18
diff -u expected.log "$out/lean.log"
python3 -B check.py >"$out/check.log"
diff -u check.log "$out/check.log"
cat "$out/lean.log" "$out/check.log"
python3 -B four.py >"$out/four.log"
diff -u four.log "$out/four.log"
cat "$out/four.log"
