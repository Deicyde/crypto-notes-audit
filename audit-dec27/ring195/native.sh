#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${1:?supply the pinned checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000195-lueck-approximation-fails/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?use lake env after building Lueck.Background.PolynomialFunctions}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
export LEAN_PATH="$out:$LEAN_PATH"
for f in Ring Twist Slots Native; do
  cp "$here/$f.lean" .
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$f.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true \
      -o "$f.olean" "$f.lean" > "$f.log" 2>&1; then cat "$f.log"; exit 1; fi
  if grep -E 'sorryAx|warning:|error:' "$f.log"; then cat "$f.log"; exit 1; fi
done
test "$(grep -c 'depends on axioms:' Native.log)" -eq 18
cat Native.log
diff -u "$here/native.log" Native.log
