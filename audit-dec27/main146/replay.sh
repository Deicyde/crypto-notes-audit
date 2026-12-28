#!/bin/sh
set -eu
src=$(cd "${1:?Pass the pinned upstream checkout}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000146-inner-product-depth-two-threshold/lean \
    notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Use lake env or the compiled pinned dependencies}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp Slice.lean "$out/"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|implemented_by|set_option)([^[:alnum:]_]|$)' "$out/Slice.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
   -DwarningAsError=true -Dpp.fullNames=true -R "$out" -o "$out/Slice.olean" "$out/Slice.lean" >"$out/lean.log" 2>&1; then
    cat "$out/lean.log"; exit 1
fi
if grep -E 'sorryAx|error:|warning:' "$out/lean.log"; then exit 1; fi
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/lean.log")" -eq 10
diff -u expected.log "$out/lean.log"
python3 -I -B check.py >"$out/check.log"
diff -u check.log "$out/check.log"
cat "$out/lean.log" "$out/check.log"
