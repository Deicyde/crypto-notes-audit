#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp "$here/DenseCore.lean" "$out/"
cd "$out"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' DenseCore.lean; then exit 1; fi
if ! LEAN_PATH="$out" elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false \
    -DrelaxedAutoImplicit=false -o DenseCore.olean DenseCore.lean >checked.log 2>&1; then cat checked.log; exit 1; fi
if grep -E 'sorryAx|warning:|error:' checked.log; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' checked.log)" -eq 9
diff -u "$here/expected.log" checked.log
cat checked.log
python3 -B "$here/layout.py" > actual.log
diff -u "$here/layout.log" actual.log
cat actual.log
