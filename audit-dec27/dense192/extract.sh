#!/bin/sh
set -eu
root=$(cd "${1:?Pass the pinned checkout}" && pwd)
src="$root/notes/000192-word-equations-length-undecidable/lean/WordEquations"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$root" rev-parse HEAD)" = "$pin"
git -C "$root" diff --quiet "$pin" -- "$src/Background/AffineForms.lean" "$src/Definitions.lean" "$src/Background/Substitution.lean"
echo 'import Std'
echo 'notation "ℕ" => Nat'
echo 'notation "ℤ" => Int'
sed -n '10,79p' "$src/Definitions.lean"
sed -n '30,34p;59,60p' "$src/Background/Substitution.lean"
echo 'end WordEquations'
sed -n '5,9p;17,18p' "$src/Background/AffineForms.lean"
echo 'end AffineForm'
echo 'end WordEquations'
