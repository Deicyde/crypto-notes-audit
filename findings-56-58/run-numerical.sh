#!/usr/bin/env bash
set -euo pipefail
src=$(cd "${1:?Pass the path to anthropics/crypto-notes}/notes/000216-cubic-bisection-tree-bound/lean" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
compiler=$(cd "$src" && elan which lean)
export LC_ALL=C
out=$(mktemp -d "${TMPDIR:-/tmp}/bisection.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
cd "$out"
export LEAN_PATH="$out"
flags=(-j1 -DmaxHeartbeats=0 -DmaxRecDepth=100000 -s65536 -DElab.async=false)
"$compiler" --version
mkdir -p Bisection/{Rule,Certificate,Run}
build_module () {
  local file="Bisection/$1"
  cp "$src/$file.lean" "$file.lean"
  "$compiler" "${flags[@]}" -o "$file.olean" "$file.lean"
  echo "$file OK"
}
for file in Rule/Messages Certificate/{Kernel,Packed,Weights,WeightTables,Tables,Program,Loops,LastStep} Run/Schedule; do build_module "$file"; done
for file in Run/{RedStates,BlueStates,Final,Checks,Segments,Numbers,RedRounds,BlueRounds,RedSegments,BlueSegments}; do build_module "$file"; done
for check in Replay Mirror Exact; do
  cp "$here/$check.lean" .
  "$compiler" "${flags[@]}" "$check.lean"
done
