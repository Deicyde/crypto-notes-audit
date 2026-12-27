#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
unset PYTHONOPTIMIZE
for file in Decision Moment; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$file.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true "$file.lean" >"$out/$file.log" 2>&1; then cat "$out/$file.log"; exit 1; fi
  if grep -E 'sorryAx|error:|warning:' "$out/$file.log"; then exit 1; fi
  test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/$file.log")" -eq 5
  diff -u "$file.log" "$out/$file.log"
  cat "$out/$file.log"
done
python3 -B finite.py >"$out/finite.log"
diff -u finite.log "$out/finite.log"
cat "$out/finite.log"
