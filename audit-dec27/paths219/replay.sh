#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for file in Cover.lean Distance.lean Detour.lean; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option)([^[:alnum:]_]|$)' "$file"; then exit 1; fi
  if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -Dpp.fullNames=true "$file" >>"$out/lean.log" 2>&1; then
    cat "$out/lean.log"
    exit 1
  fi
done
if grep -E 'sorryAx|error:|warning:' "$out/lean.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/lean.log")" -eq 12
diff -u expected.log "$out/lean.log"
python3 -B boxes.py > "$out/boxes.log"
diff -u boxes.log "$out/boxes.log"
cat "$out/lean.log" "$out/boxes.log"
