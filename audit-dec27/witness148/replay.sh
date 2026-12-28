#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass a checkout of the pinned source}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000017-index-of-encryption-and-complexity-notes/lean/shared notes/000148-forrelation-not-in-ac0p/lean
: "${LEAN_PATH:?Set the pinned project module roots and Mathlib search path}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
sh "$here/extract.sh" "$repo" > "$out/Slice.lean"
for name in Weights Witness Slice Covers Compare Hybrid Lists; do
  if [ "$name" != Slice ];then cp "$here/$name.lean" "$out";fi
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' "$out/$name.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true -o "$out/$name.olean" "$out/$name.lean" >> "$out/run.log" 2>&1; then cat "$out/run.log";exit 1;fi
done
if grep -E 'sorryAx|error:|warning:' "$out/run.log";then exit 1;fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")" -eq 44
diff -u "$here/expected.log" "$out/run.log"
python3 -I -B "$here/test.py" > "$out/python.log"
diff -u "$here/test.log" "$out/python.log"
cat "$out/run.log" "$out/python.log"
