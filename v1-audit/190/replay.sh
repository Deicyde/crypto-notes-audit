#!/usr/bin/env bash
set -eu
: "${SOURCE_ROOT:?Set SOURCE_ROOT to the upstream checkout}"
: "${LEAN_PATH:?Provide the pinned Mathlib and dependency search paths}"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$SOURCE_ROOT" rev-parse HEAD)" = "$pin"
root=$(cd "$SOURCE_ROOT" && pwd)
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
shared=notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Computability
localdir=notes/000190-one-relator-membership-undecidable/lean/SubgroupMembership/OneRelator
for src in "$shared"/WhilePrograms "$localdir"/Networks "$localdir"/Gadgets "$localdir"/Bennett; do
  git -C "$root" show "$pin:$src.lean" > "$out/${src##*/}.lean"
done
cat > "$out/Base.lean" <<'IMPORTS'
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Basic.Finite.Sum
IMPORTS
{
  sed -n '2,64p' "$out/WhilePrograms.lean"
  echo 'end WhileProgram'
  echo 'end Complexity'
  for m in Networks Gadgets Bennett; do
    sed '/^import /d' "$out/$m.lean"
  done
} >> "$out/Base.lean"
lean +leanprover/lean4:v4.34.1 -j1 -Dlinter.all=false -R "$out" -o "$out/Base.olean" "$out/Base.lean"
lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Divergence.lean
