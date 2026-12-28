#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
modules='Counts Variation Expansion Correct Bounds Calibration Pairs'
for m in $modules; do
  cp "$m.lean" "$out/"
done
cd "$out"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' *.lean; then exit 1; fi
export LEAN_PATH="$out"
for m in $modules; do
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true \
      -o "$m.olean" "$m.lean" >> reports 2>&1; then
    cat reports
    exit 1
  fi
done
if grep -E 'sorryAx|error:|warning:' reports; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' reports)" -eq 51
diff -u "$src/expected.log" reports
python3 -I -B "$src/check.py" > finite
diff -u "$src/expected-python.log" finite
cat reports
