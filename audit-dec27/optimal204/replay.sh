#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
cp Bounds.lean Sharp.lean Gap.lean Quarter.lean "$temp/"
(
  cd "$temp"
  export LEAN_PATH="$PWD"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
  for m in Bounds Sharp Gap Quarter; do
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true \
      -o "$m.olean" "$m.lean" >"$m.out" 2>&1; then
      cat "$m.out" >&2
      exit 1
    fi
    cat "$m.out" >> lean.out
  done
  if grep -E 'sorryAx|error:|warning:' lean.out; then exit 1; fi
  test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' lean.out)" -eq 20
)
diff -u expected.log "$temp/lean.out"
python3 -I -B check.py >"$temp/check"
diff -u check.log "$temp/check"
cat "$temp/lean.out" "$temp/check"
