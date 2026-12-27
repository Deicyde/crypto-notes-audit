#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned crypto-notes checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
root="$repo/notes/000017-index-of-encryption-and-complexity-notes/lean/shared"
mod=Shared/Complexity/Definitions/WordRAM
git -C "$repo" diff --quiet "$pin" -- "$root/$mod.lean"
src="$repo/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime"
git -C "$repo" diff --quiet "$pin" -- "$src/Definitions.lean" "$src/Definitions/InMemory.lean"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
mkdir -p "$out/Shared/Complexity/Definitions"
cp "$here/MemoryCounter.lean" "$here/Counter.lean" "$here/Compare.lean" "$out"
cd "$out"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Counter.lean Compare.lean MemoryCounter.lean; then exit 1; fi
runlean() {
  elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false "$@"
}
runlean -R "$root" -o "$mod.olean" "$root/$mod.lean"
runlean -o Counter.olean Counter.lean > run.log || { cat run.log; exit 1; }
runlean -o Compare.olean Compare.lean >> run.log || { cat run.log; exit 1; }
mod=RamLinearTime/Definitions/InMemory
mkdir -p "$out/RamLinearTime/Definitions"
{
  cat <<'PREFIX'
import Std
notation "ℕ" => Nat
def Function.update {α β : Type} [DecidableEq α] (f : α → β) (k : α) (b : β) : α → β :=
  fun a => if a = k then b else f a
theorem Function.update_apply {α β : Type} [DecidableEq α] (f : α → β) (k : α) (b : β) (a : α) :
    Function.update f k b a = if a = k then b else f a := rfl
namespace RamLinearTime
PREFIX
  sed -n '25,31p' "$src/Definitions.lean"
  echo 'end RamLinearTime'
  sed -n '10,81p;90,97p;116p' "$src/Definitions/InMemory.lean"
  echo 'end'
} > "$out/$mod.lean"
cmp "$here/MemorySource.lean" "$out/$mod.lean"
runlean -o "$mod.olean" "$mod.lean"
runlean -o MemoryCounter.olean MemoryCounter.lean >> run.log || { cat run.log; exit 1; }
test "$(grep -c 'depends on axioms:' run.log)" -eq 22
if grep -E 'sorryAx|warning:|error:' run.log; then exit 1; fi
diff -u "$here/expected.log" run.log
cat run.log
