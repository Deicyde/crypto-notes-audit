#!/bin/sh
set -eu
repo=$(CDPATH='' cd -- "${1:?Pass the checkout containing the upstream pin}" && pwd)
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
: "${LEAN_PATH:?Use the Mathlib environment from the pinned project}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
unset PYTHONOPTIMIZE
cp "$here/Path.lean" "$out/"
{
  echo 'import Path'
  python3 -B "$here/extract.py" "$repo" Witness Rounds Slide Chain Leaves Window Game Result Final
} > "$out/Full.lean"
cd "$out"
for name in Path Full; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac)([^[:alnum:]_]|$)' "$name.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true -o "$name.olean" "$name.lean" >> run.log 2>&1; then cat run.log;exit 1; fi
done
if grep -E 'error:|warning:|sorryAx' run.log;then cat run.log; exit 1;fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' run.log)" -eq 62
diff -u "$here/expected.log" run.log
python3 -B "$here/test.py" > test.log
diff -u "$here/test.log" test.log
cat run.log test.log
