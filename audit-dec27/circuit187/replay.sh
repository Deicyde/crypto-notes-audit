#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned upstream checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000187-3sum-worst-to-average/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run under lake env or set LEAN_PATH to the compiled pinned modules}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for file in Cutoff WireBudget Endpoint Lists Graphs Mixtures Robust; do
  cp "$here/$file.lean" "$out/"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$out/$file.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dlinter.all=false -Dpp.fullNames=true -R "$out" -o "$out/$file.olean" \
    "$out/$file.lean" >> "$out/run.log" 2>&1; then cat "$out/run.log"; exit 1; fi
done
if grep -E 'sorryAx|error:|warning:' "$out/run.log"; then exit 1; fi
test "$(grep -c 'depends on axioms:' "$out/run.log")" -eq 44
diff -u "$here/expected.log" "$out/run.log"
cat "$out/run.log"
