#!/bin/sh
set -eu
repo=$(cd "${1:?supply the source repository}" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
: "${LEAN_PATH:?run in the note 17 lake environment}"
unset PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
cd "$out"
cp "$here"/Rows.lean "$here"/Transfer.lean "$here"/Lower.lean "$here"/../../v1-audit/161/Blocks.lean .
python3 -B "$here/extract.py" "$repo"
for name in Rows Concepts Transfer Blocks Lower; do
  if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$name.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -Dpp.fullNames=true -o "$name.olean" "$name.lean" >>actual.log 2>&1; then cat actual.log; exit 1; fi
done
if grep -E 'sorryAx|warning:|error:' actual.log; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' actual.log)" -eq 15
diff -u "$here/expected.log" actual.log
cat actual.log
