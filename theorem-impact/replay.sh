#!/bin/sh
set -eu
src=$(cd "${1:?Pass the pinned crypto-notes checkout}" && pwd)
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
bash 162/replay.sh "$src" > "$build/162.log" || { cat "$build/162.log"; exit 1; }
cmp "$build/162.log" 162/check.log
echo 'Note 162 matched the expected log.'
for check in Collisions AbstractRows; do
  lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DwarningAsError=true "185/$check.lean" > "$build/$check.log" || { cat "$build/$check.log"; exit 1; }
  cmp "$build/$check.log" "185/$check.log"
  echo "Note 185 $check matched the expected log."
done
