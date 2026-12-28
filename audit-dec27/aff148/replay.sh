#!/bin/sh
set -eu
: "${LEAN_PATH:?Run under the pinned Mathlib lake env}"
repo=$(cd "${1:?Pass the pinned checkout}" && pwd)
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$dir"
sh "$src/extract.sh" "$repo"
cp "$src"/MatrixCase.lean "$src"/Scalar.lean "$src"/Faces.lean .
export LEAN_PATH="$dir:$LEAN_PATH"
for f in Pinned MatrixCase Scalar Faces; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|unsafe|native_decide|sorryAx|extern|implemented_by|set_option|axiom)([^[:alnum:]_]|$)' "$f.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true -DwarningAsError=true -o "$f.olean" "$f.lean" >> run.log 2>&1; then cat run.log; exit 1; fi
done
if grep -E 'sorryAx|warning:|error:' run.log; then cat run.log; exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' run.log)" -eq 17
diff -u "$src/expected.log" run.log
unset PYTHONOPTIMIZE
python3 -B "$src/check.py" > finite.log
diff -u "$src/finite.log" finite.log
cat run.log finite.log
