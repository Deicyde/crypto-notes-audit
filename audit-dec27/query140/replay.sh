#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
export LEAN_PATH="$out"
unset PYTHONOPTIMIZE
python3 -I -B "$here/check.py" > finite.log
diff -u "$here/expected-python.log" finite.log
for mod in DecisionTree Tree Peak Majority; do
  cp "$here/$mod.lean" .
  case "$mod" in
    DecisionTree) ! grep -q '^import ' "$mod.lean" ;;
    Tree) test "$(grep '^import ' "$mod.lean")" = "$(printf 'import Std\nimport DecisionTree')" ;;
    Peak) test "$(grep '^import ' "$mod.lean")" = 'import Std' ;;
    Majority) test "$(grep '^import ' "$mod.lean")" = 'import Peak' ;;
  esac
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$mod.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DwarningAsError=true \
    -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true \
    -o "$mod.olean" "$mod.lean" >> run.log 2>&1; then cat run.log; exit 1; fi
done
if grep -E 'warning:|error:|sorryAx' run.log; then cat run.log; exit 1; fi
test "$(grep -Ec '^.Audit140\..*(depends on axioms:|does not depend on any axioms)' run.log)" -eq 31
diff -u "$here/expected.log" run.log
cat run.log
