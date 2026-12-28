#!/bin/sh
set -eu
src=$(cd "${1:?Pass the pinned upstream checkout}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000140-aaronson-ambainis-proof/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run with the pinned Mathlib dependencies in lake env}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -I -B extract.py "$src" Upper > "$out/Check.lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|implemented_by|set_option|partial)([^[:alnum:]_]|$)' "$out/Check.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
   -DwarningAsError=true -Dpp.fullNames=true -R "$out" "$out/Check.lean" >"$out/lean.log" 2>&1; then
    cat "$out/lean.log"; exit 1
fi
if grep -E 'sorryAx|error:|warning:' "$out/lean.log"; then exit 1; fi
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/lean.log")" -eq 11
diff -u expected.log "$out/lean.log"
cat "$out/lean.log"
