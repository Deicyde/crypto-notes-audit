#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${SOURCE_ROOT:?Set SOURCE_ROOT to the pinned checkout}"
: "${LEAN_PATH:?Set LEAN_PATH to Mathlib and its dependencies}"
test "$(git -C "$SOURCE_ROOT" rev-parse HEAD)" = a9d52cd52f439085d5bcb306a8c318cd258878e9
root="$SOURCE_ROOT/notes/000205-three-query-lcc-bound/lean"
module=ThreeQueryLCC/Correctors/Multilinear
git -C "$root" diff --quiet HEAD -- "$module.lean"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
mkdir -p "$temp/ThreeQueryLCC/Correctors"
lean +leanprover/lean4:v4.34.1 -j1 -R "$root" -o "$temp/$module.olean" "$root/$module.lean"
LEAN_PATH="$temp:$LEAN_PATH" lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false Defect.lean | diff -u Defect.log -
