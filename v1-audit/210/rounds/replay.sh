#!/bin/sh
set -eu
: "${LEAN_PATH:?Set LEAN_PATH to the Shared and Mathlib build directories for the pinned project.}"
src=$(cd "${1:?Specify the upstream checkout.}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000210-gowers-u4-polynomial-inverse/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
cd "$(dirname "$0")"
here=$PWD
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
python3 -I -B "$here/collect.py" "$src" >Full.lean
lean +leanprover/lean4:v4.34.1 -j1 --tstack=65536 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dlinter.all=false -DwarningAsError=true Full.lean >Full.log
diff -u "$here/Full.log" Full.log
for n in iteration symmetry glue
do
  python3 -I -B "$here/$n.py" >"$n.log"
  diff -u "$here/$n.log" "$n.log"
done
