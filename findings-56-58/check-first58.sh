#!/usr/bin/env bash
# Usage: bash check-first58.sh /path/to/crypto-notes
# Needs the version of Lean pinned by Note 216. Builds only the pure Lean modules in scratch.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
source_root="$(cd "${1:?Pass a checkout of anthropics/crypto-notes}/notes/000216-cubic-bisection-tree-bound/lean" && pwd)"
cd "$source_root"
if command -v elan >/dev/null 2>&1; then
  compiler="$(elan which lean)"
else
  compiler="$(command -v lean)"
fi
"$compiler" --version
out="$(mktemp -d "${TMPDIR:-/tmp}/first58.XXXXXXXX")"
trap 'rm -rf -- "$out"' EXIT
mkdir -p "$out"/Bisection/{Rule,Certificate}
cp "$here/First.lean" "$out"
cd "$out"
export LEAN_PATH="$out"
flags=(-j1 -DmaxHeartbeats=0 -DmaxRecDepth=100000 -s65536)
for file in Bisection/Rule/Messages Bisection/Certificate/{Kernel,Packed,Weights,WeightTables,Tables,Program}; do
  cp "$source_root/$file.lean" "$file.lean"
  "$compiler" "${flags[@]}" -o "$file.olean" "$file.lean"
done
"$compiler" "${flags[@]}" First.lean
