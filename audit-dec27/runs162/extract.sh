#!/bin/sh
set -eu
root=$(cd "$1" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$root" rev-parse HEAD)" = "$pin"
note=notes/000162-ram-time-in-less-space/lean/RamSpace/LogarithmicCost
shared=notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions
git -C "$root" show "$pin:$shared/Classes.lean" > Classes.lean
git -C "$root" show "$pin:$note/Statement.lean" > Statement.lean
{
  echo 'import Mathlib.Data.Nat.Size'
  echo 'import Mathlib.Data.Int.Basic'
  echo 'import Mathlib.Algebra.Group.Pi.Basic'
  echo 'import Mathlib.Logic.Function.Iterate'
  echo 'import Mathlib.Logic.Function.Basic'
  echo 'namespace Complexity'
  sed -n '15p' Classes.lean
  echo 'end Complexity'
  sed -n '10,71p' Statement.lean | sed 's/open Complexity Filter/open Complexity/'
  echo 'end RamSpace.LogarithmicCost'
} > Pinned.lean
