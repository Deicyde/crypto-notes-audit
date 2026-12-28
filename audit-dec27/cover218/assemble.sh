#!/bin/sh
set -eu
src=$(cd "${1:?path to crypto-notes checkout}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
dir=notes/000218-cube-essential-cover-size/lean/EssentialCovers
cat <<'LEAN'
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Order.Bounds.Defs

/- Definitions copied from the CC0 source in assemble.sh. -/
LEAN
git -C "$src" show "$pin:$dir/Definitions.lean" | sed -n '10,45p;67,75p'
cat Faces.lean
