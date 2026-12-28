#!/bin/sh
set -eu
repo=$(cd "$1" && pwd)
cd "$(dirname "$0")"
: "${LEAN_PATH:?use the pinned Mathlib environment}"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
lib=notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/LinearAlgebra
base=notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
extract() {
    git -C "$repo" show "$pin:$1.lean" > "$out/input"
    sed -n "$2" "$out/input"
    echo
}
{
    echo 'import Mathlib.Analysis.SpecialFunctions.Pow.Real'
    echo 'import Mathlib.Analysis.SpecificLimits.Normed'
    echo 'import Mathlib.Data.Nat.Log'
    echo 'import Mathlib.Data.Set.Card'
    echo 'import Mathlib.Algebra.Notation.Support'
    echo 'import Mathlib.Tactic.GCongr'
    echo 'import Mathlib.Tactic.Linarith'
    echo 'import Mathlib.Tactic.Ring'
    echo 'namespace Shared'
    extract "$lib/Definitions/Growth" '15,16p'
    echo 'end Shared'
    extract "$lib/Growth" '7,12p;15,37p;45,53p;56p;65p'
    echo 'end Shared'
    extract "$lib/Limits" '5,8p'
    extract "$base/Definitions/RAM" '5,113p'
    extract "$base/Models/Bounds" '7,43p'
    echo 'end SatTimeSpace'
    cat Rate.lean
} > "$out/Check.lean"
lean +leanprover/lean4:v4.34.1 -j1 -R "$out" -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$out/Check.lean"
