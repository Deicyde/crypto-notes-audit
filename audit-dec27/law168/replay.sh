#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for file in Queries.lean Batches.lean; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' "$file"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false \
    -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true "$file" >> "$out/lean" 2>&1; then
    cat "$out/lean"
    exit 1
  fi
done
if grep -E 'sorryAx|error:|warning:' "$out/lean"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/lean")" -eq 17
diff -u expected.log "$out/lean"
python3 -I -B check.py "$@" > "$out/finite"
diff -u check.log "$out/finite"
cat "$out/lean" "$out/finite"
