#!/bin/sh
set -eu
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
root=$(cd "$1" && pwd)
base=notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/MvPolynomial
git -C "$root" show "$pin:$base/Defs.lean" > upstream.lean
{
  echo 'import Mathlib.Algebra.MvPolynomial.Degrees'
  echo 'import Mathlib.Algebra.MvPolynomial.Eval'
  echo 'import Mathlib.Algebra.Field.ZMod'
  echo 'import Mathlib.LinearAlgebra.Matrix.Rank'
  echo 'import Mathlib.Tactic.FinCases'
  sed -n '5,26p' upstream.lean
} > Pinned.lean
