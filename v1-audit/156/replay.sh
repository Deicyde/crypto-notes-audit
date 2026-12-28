#!/bin/bash
set -eu
repo="$(cd "$1" && pwd)"
cd "$(dirname "$0")"
: "$LEAN_PATH"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
git -C "$repo" show "$pin:notes/000156-ma-not-fixed-polynomial-size/lean/MALowerBound/Family.lean" > "$out/Family.lean"
{
  echo 'import Mathlib.Algebra.Field.Basic'
  echo 'import Mathlib.Data.Fintype.Card'
  echo 'import Mathlib.Data.Finset.Card'
  echo 'import Mathlib.Algebra.BigOperators.Group.Finset.Basic'
  echo 'import Mathlib.Logic.Function.Basic'
  sed -n '10,12p;16,28p;32,35p' "$out/Family.lean"
  cat Steps.lean
} >"$out/Check.lean"
lean +leanprover/lean4:v4.34.1 -R "$out" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$out/Check.lean"
