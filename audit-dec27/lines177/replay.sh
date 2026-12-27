#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "${1:?Pass the source checkout as the first argument}" && pwd)
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -B "$here/extract.py" "$src" > "$out/Combined.lean"
cd "$out"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Combined.lean; then exit 1; fi
if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true Combined.lean > actual.log 2>&1; then cat actual.log; exit 1; fi
if grep -E 'warning:|error:|sorryAx' actual.log; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' actual.log)" -eq 24
diff -u "$here/expected.log" actual.log
cat actual.log
