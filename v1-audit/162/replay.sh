#!/bin/bash
set -eu
root=$(cd "$1" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$root" rev-parse HEAD)" = "$pin"
: "$LEAN_PATH"
shared=notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions
note=notes/000162-ram-time-in-less-space/lean/RamSpace/LogarithmicCost
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
git -C "$root" show "$pin:$shared/Classes.lean" > "$out/Classes.lean"
git -C "$root" show "$pin:$note/Statement.lean" > "$out/Statement.lean"
{
    echo 'import Mathlib.Data.Nat.Size'
    echo 'import Mathlib.Data.Int.Basic'
    echo 'import Mathlib.Algebra.Group.Pi.Basic'
    echo 'import Mathlib.Logic.Function.Iterate'
    echo 'import Mathlib.Logic.Function.Basic'
    echo 'namespace Complexity'
    sed -n '15p' "$out/Classes.lean"
    echo 'end Complexity'
    sed -n '10,71p' "$out/Statement.lean" | sed 's/open Complexity Filter/open Complexity/'
    echo 'end RamSpace.LogarithmicCost'
    tail -n +2 Cook.lean
} > "$out/Check.lean"
lean +leanprover/lean4:v4.34.1 -R "$out" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$out/Check.lean"
