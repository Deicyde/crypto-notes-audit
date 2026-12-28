#!/bin/sh
set -eu
# Prepare only the two machine definitions. The in-memory extract keeps
# runOn, replacing the Mathlib notation for function iteration below.
src=$1
out=$2
base="$src/notes/000017-index-of-encryption-and-complexity-notes/lean/shared"
ram="$src/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime"
mkdir -p "$out/Shared/Complexity/Definitions" "$out/RamLinearTime/Definitions"
cp "$base/Shared/Complexity/Definitions/WordRAM.lean" "$out/Shared/Complexity/Definitions/"
{
  cat <<'LEAN'
import Std
notation "ℕ" => Nat
def Function.update {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) (i : α) : β :=
  if i = k then v else f i
def iterate165 {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k+1, x => f (iterate165 f k x)
local notation:max f:max "^[" k "]" => iterate165 f k
namespace RamLinearTime
LEAN
  sed -n '25,31p' "$ram/Definitions.lean"
  echo 'end RamLinearTime'
  sed -n '10,97p' "$ram/Definitions/InMemory.lean"
  echo 'end RamLinearTime.InMemory'
  echo 'end'
} > "$out/RamLinearTime/Definitions/InMemory.lean"
{
  echo 'import Shared.Complexity.Definitions.WordRAM'
  echo 'import RamLinearTime.Definitions.InMemory'
  echo 'namespace Complexity.WordRAM'
  sed -n '25,39p' "$base/Shared/Complexity/Definitions/WordMachine.lean"
  echo 'end Machine'
  echo 'end Complexity.WordRAM'
} > "$out/WordSource.lean"
