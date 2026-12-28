#!/bin/sh
set -eu
src=$(cd "${1:?Pass the pinned Git checkout}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
base=notes/000155-nondeterministic-bp-beyond-nechiporuk/lean/Nechiporuk
cat <<'LEAN'
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Ring.Finset
/- Subset of CC0 Note 155 extracted verbatim from the Git pin. -/
namespace Nechiporuk
LEAN
git -C "$src" show "$pin:$base/Definitions/Programs.lean" | sed -n '51,52p'
git -C "$src" show "$pin:$base/Definitions/Functions.lean" | sed -n '19,24p'
echo 'end Nechiporuk'
git -C "$src" show "$pin:$base/StorageAccess/Cycles.lean" | sed -n '14,46p'
echo 'end Nechiporuk.Storage'
cat Order.lean Wires.lean Seeds.lean
