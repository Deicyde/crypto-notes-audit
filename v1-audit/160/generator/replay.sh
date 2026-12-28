#!/bin/sh
set -eu
: "${LEAN_PATH:?Set LEAN_PATH to the pinned SizeDepth, Shared and Mathlib build directories.}"
src=$(cd "${1:?Specify the upstream checkout.}" && pwd)
cd "$(dirname "$0")"
here=$PWD
audit=$(cd "${2:-../../..}" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
python3 -I -B "$here/collect.py" "$src" "$audit" >Full.lean
lean +leanprover/lean4:v4.34.1 -j1 --tstack=65536 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dlinter.all=false -DwarningAsError=true Full.lean >Full.log
diff -u "$here/Full.log" Full.log
for n in phases record
do
  python3 -I -B "$here/$n.py" >"$n.log"
  diff -u "$here/$n.log" "$n.log"
done
