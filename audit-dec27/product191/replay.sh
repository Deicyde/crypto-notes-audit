#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
unset PYTHONOPTIMIZE
export LEAN_PATH="$out"
for name in Algebra Switch Geometry Separation; do
  cp "$name.lean" "$out/"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by)([^[:alnum:]_]|$)' "$out/$name.lean"; then exit 1; fi
  if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
     -DwarningAsError=true -Dpp.fullNames=true -R "$out" -o "$out/$name.olean" "$out/$name.lean" >>"$out/reports" 2>&1; then
     cat "$out/reports"; exit 1
  fi
done
if grep -E 'sorryAx|warning:|error:' "$out/reports"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/reports")" -eq 26
diff -u expected.log "$out/reports"
python3 -I -B check.py >"$out/check"
diff -u expected-python.log "$out/check"
cat "$out/reports"
