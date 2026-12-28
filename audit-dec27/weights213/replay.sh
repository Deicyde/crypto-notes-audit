#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
export LEAN_PATH="$out"
for mod in Profile Criterion Examples; do
  cp "$here/$mod.lean" .
  case "$mod" in
    Profile|Examples) dep=Std ;;
    Criterion) dep=Profile ;;
  esac
  test "$(grep '^import ' "$mod.lean")" = "import $dep"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$mod.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DwarningAsError=true \
    -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true \
    -o "$mod.olean" "$mod.lean" >> run.log 2>&1; then cat run.log; exit 1; fi
done
if grep -E 'warning:|error:|sorryAx' run.log; then cat run.log; exit 1; fi
test "$(grep -Ec '^.Weights213\..*(depends on axioms:|does not depend on any axioms)' run.log)" -eq 23
diff -u "$here/expected.log" run.log
cat run.log
