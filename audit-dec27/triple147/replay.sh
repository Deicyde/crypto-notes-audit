#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
python3 -I -B generate.py > "$out/Blocks.lean"
cmp Blocks.lean "$out/Blocks.lean"
for name in Blocks Cube Split Three Costs; do
  if [ "$name" != Blocks ]; then cp "$name.lean" "$out/"; fi
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' "$out/$name.lean"; then exit 1;fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DwarningAsError=true -Dpp.fullNames=true -DmaxHeartbeats=3000000 -s 32768 -R "$out" \
      -o "$out/$name.olean" "$out/$name.lean" >> "$out/reports" 2>&1;then cat "$out/reports";exit 1;fi
done
if grep -E 'sorryAx|error:|warning:' "$out/reports";then exit 1;fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/reports")" -eq 23
diff -u expected.log "$out/reports"
python3 -I -B check.py > "$out/check.log"
diff -u check.log "$out/check.log"
cat "$out/reports" "$out/check.log"
