#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
unset LEAN_PATH PYTHONOPTIMIZE
for mod in AllDegrees Profile; do
  cp "$here/$mod.lean" .
  test "$(grep -c '^import ' "$mod.lean")" -eq 1
  grep -qx 'import Std' "$mod.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$mod.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DwarningAsError=true \
    -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true \
    -o "$mod.olean" "$mod.lean" >> run.log 2>&1; then cat run.log; exit 1; fi
done
if grep -E 'warning:|error:|sorryAx' run.log; then cat run.log; exit 1; fi
test "$(grep -c '^.Audit212\..* depends on axioms:' run.log)" -eq 11
diff -u "$here/expected.log" run.log
python3 -I -B "$here/check.py" > arithmetic.log
diff -u "$here/expected-python.log" arithmetic.log
cat run.log
