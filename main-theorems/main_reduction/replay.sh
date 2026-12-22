#!/bin/bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "${1:-$here/../source}" && pwd)"
share="$root/notes/000017-index-of-encryption-and-complexity-notes/lean/shared"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
mkdir -p "$build/Shared/Complexity/Definitions"
cd "$share"
export LEAN_PATH="$build"
for part in Circuit WordRAM; do
  mod="Shared/Complexity/Definitions/$part"
  lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -o "$build/$mod.olean" "$mod.lean"
done
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false "$here/ReductionCheck.lean"
