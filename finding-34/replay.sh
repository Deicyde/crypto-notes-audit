#!/bin/sh
# Run from the audit checkout or any directory, with a local upstream checkout.
set -eu
src=${1:?Pass the path to an anthropics/crypto-notes git checkout}
src=$(cd "$src" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
shared=notes/000017-index-of-encryption-and-complexity-notes/lean/shared
note=notes/000173-frege-depth-hierarchy/lean/DepthHierarchy
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
runlean() { lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DwarningAsError=true "$@"; }
extract() { git -C "$src" show "$pin:$1"; }
mkdir -p "$build/Shared/ProofSystems" "$build/DepthHierarchy/Definitions" "$build/DepthHierarchy/Formulas"
compile() { runlean -R "$build" -o "$build/$1.olean" "$build/$1.lean"; }
for mod in CNF Derivation; do
  path="Shared/ProofSystems/$mod"
  extract "$shared/$path.lean" > "$build/$path.lean"
  compile "$path"
done

# The proof rules use only Std and the Nat notation from Mathlib.
extract "$note/Definitions/SequentCalculus.lean" > "$build/original.lean"
sed '1s/^import Mathlib$/import Std/;s/ℕ/Nat/g' "$build/original.lean" > "$build/DepthHierarchy/Definitions/SequentCalculus.lean"
compile DepthHierarchy/Definitions/SequentCalculus

# Read the original naming predicate. Omit the two unused finiteness
# fields of ThreeCNF, its enumeration and the unrelated lemmas.
extract "$note/Formulas/ThreeCNF.lean" > "$build/three.lean"
{
  sed -n '1,9p;16,19p;22p;26,29p;44,49p' "$build/three.lean"
  echo 'end DepthHierarchy'
} > "$build/DepthHierarchy/Formulas/ThreeCNF.lean"
compile DepthHierarchy/Formulas/ThreeCNF
runlean Note173.lean
runlean Note173Names.lean
