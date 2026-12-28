#!/bin/sh
set -eu
repo=$(CDPATH='' cd -- "${1:?Pass the pinned source checkout}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000017-index-of-encryption-and-complexity-notes/lean/shared notes/000184-pcp-by-determinants/lean
: "${LEAN_PATH:?Run with the pinned Mathlib in LEAN_PATH}"
unset PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
sh extract.sh "$repo" > "$out/Inputs184.lean"
for name in Recovery Cuts Inputs184 Ordering; do
  if [ "$name" != Inputs184 ]; then cp "$name.lean" "$out/";fi
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|implemented_by|set_option)([^[:alnum:]_]|$)' "$out/$name.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DwarningAsError=true -Dpp.fullNames=true -R "$out" -o "$out/$name.olean" "$out/$name.lean" >>"$out/lean.log" 2>&1; then
    cat "$out/lean.log"; exit 1
  fi
done
if grep -E 'sorryAx|error:|warning:' "$out/lean.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/lean.log")" -eq 24
diff -u expected.log "$out/lean.log"
python3 -I -B check.py > "$out/check.log"
diff -u check.log "$out/check.log"
cat "$out/lean.log" "$out/check.log"
