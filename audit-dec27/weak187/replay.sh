#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
export LEAN_PATH="$out"
unset PYTHONOPTIMIZE
for name in Sampler Lift Schedule Triangle; do
  cp "$here/$name.lean" .
  case "$name" in
    Lift) test "$(grep '^import ' Lift.lean)" = "import Sampler" ;;
    *) test "$(grep '^import ' "$name.lean")" = 'import Std' ;;
  esac
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$name.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true -o "$name.olean" "$name.lean" >> reports 2>&1; then
    cat reports; exit 1
  fi
done
if grep -E 'warning:|error:|sorryAx' reports; then exit 1; fi
test "$(grep -Ec '^.Weak187\..*(depends on axioms:|does not depend on any axioms)' reports)" -eq 24
diff -u "$here/expected.log" reports
python3 -I -B "$here/check.py" > finite
diff -u "$here/expected-python.log" finite
cat reports
