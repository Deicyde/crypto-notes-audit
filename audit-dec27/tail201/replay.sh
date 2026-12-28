#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp Certificate.lean "$out/"
test "$(grep -c '^import ' "$out/Certificate.lean")" -eq 1
grep -qx 'import Std' "$out/Certificate.lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$out/Certificate.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true -R "$out" -o "$out/Certificate.olean" "$out/Certificate.lean" > "$out/run" 2>&1; then
  cat "$out/run"; exit 1
fi
if grep -E 'warning:|error:|sorryAx' "$out/run"; then cat "$out/run"; exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run")" -eq 7
diff -u expected.log "$out/run"
python3 -I -B check.py > "$out/check"
diff -u check.log "$out/check"
cat "$out/run" "$out/check"
