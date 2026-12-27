#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
unset PYTHONOPTIMIZE
for file in Round Parameter Odd; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|implemented_by|extern)([^[:alnum:]_]|$)' "$file.lean"; then exit 1; fi
  if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true "$file.lean" >> "$out/lean.log" 2>&1; then cat "$out/lean.log"; exit 1; fi
done
if grep -E 'sorryAx|error:|warning:' "$out/lean.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/lean.log")" -eq 17
python3 -B check.py > "$out/check.log"
diff -u expected.log "$out/lean.log"
diff -u check.log "$out/check.log"
cat "$out/lean.log" "$out/check.log"
