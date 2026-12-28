#!/bin/sh
set -eu
repo=$(CDPATH='' cd -- "${1:?Pass the pinned crypto-notes checkout}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs \
  notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Cubic.lean
: "${LEAN_PATH:?Run in the pinned Mathlib environment}"
unset PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
sh extract.sh "$repo" > "$out/Original.lean"
cp Charge.lean Inverse.lean check.py "$out/"
here=$PWD
cd "$out"
export LEAN_PATH="$out:$LEAN_PATH"
for name in Original Charge Inverse; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|implemented_by|set_option)([^[:alnum:]_]|$)' "$name.lean"; then exit 1; fi
  if ! lean +leanprover/lean4:v4.34.1 -j1 -R . -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DwarningAsError=true -Dpp.fullNames=true -DmaxHeartbeats=950000 --tstack=65536 \
      -o "$name.olean" "$name.lean" >> lean.log 2>&1; then cat lean.log; exit 1; fi
done
if grep -E 'sorryAx|error:|warning:' lean.log; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' lean.log)" -eq 24
diff -u "$here/expected.log" lean.log
python3 -B -I check.py > check.log
diff -u "$here/expected-python.log" check.log
cat lean.log check.log
