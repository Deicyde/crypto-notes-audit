#!/bin/sh
set -eu
: "${LEAN_PATH:?Run under lake env in the pinned Mathlib project}"
root=$(cd "${1:?Pass the pinned crypto-notes checkout}" && pwd)
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$dir"
sh "$src/extract.sh" "$root"
cp "$src"/Transfer.lean "$src"/Last.lean "$src"/Example.lean .
sh "$src/assemble.sh"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|unsafe|native_decide|sorryAx|extern|implemented_by|set_option|axiom)([^[:alnum:]_]|$)' Check.lean; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true -DwarningAsError=true -o Check.olean Check.lean > run.log 2>&1; then cat run.log; exit 1; fi
if grep -E 'sorryAx|warning:|error:' run.log; then cat run.log; exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' run.log)" -eq 16
diff -u "$src/expected.log" run.log
unset PYTHONOPTIMIZE
for f in words gaps; do
  python3 -B "$src/$f.py" > "$f.log"
  diff -u "$src/$f.log" "$f.log"
done
cat run.log words.log gaps.log
