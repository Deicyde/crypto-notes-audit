#!/bin/sh
set -eu
src=$(cd "${1:?Pass the pinned upstream checkout}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000140-aaronson-ambainis-proof/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run with pinned Mathlib dependencies in lake env}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -I -B source.py "$src" > "$out/Base.lean"
for f in Batch Pointer Balanced Packets Sharp Lift Stop Two; do cp "$f.lean" "$out/"; done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|implemented_by|set_option|partial)([^[:alnum:]_]|$)' "$out"/*.lean; then exit 1; fi
export LEAN_PATH="$out:$LEAN_PATH"
for f in Base Batch Pointer Balanced Packets Sharp Lift Stop Two; do
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DwarningAsError=true -Dpp.fullNames=true -DmaxHeartbeats=2500000 --tstack=65536 \
      -R "$out" -o "$out/$f.olean" "$out/$f.lean" >> "$out/lean.log" 2>&1; then
    cat "$out/lean.log"; exit 1
  fi
done
if grep -E 'sorryAx|error:|warning:' "$out/lean.log"; then exit 1; fi
test "$(grep -Ec "^'Round140\..*' depends on axioms: \[(propext|propext, Quot.sound|propext, Classical.choice, Quot.sound)\]$" "$out/lean.log")" -eq 51
diff -u expected.log "$out/lean.log"
cat "$out/lean.log"
