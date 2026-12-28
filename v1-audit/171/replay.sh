#!/bin/sh
set -eu
src=$(cd "$1" && pwd)
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$dir"
shared="$src/notes/000017-index-of-encryption-and-complexity-notes/lean/shared"
toolchain=$(cat "$src/notes/000171-random-cnf-bounded-depth-frege/lean/lean-toolchain")
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
mkdir -p "$out/Shared/ProofSystems"
for m in CNF Derivation Frege FregeDepth FregeComplete; do
    lean "+$toolchain" -j1 --root="$shared" -o "$out/Shared/ProofSystems/$m.olean" "$shared/Shared/ProofSystems/$m.lean"
done
lean "+$toolchain" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Depth.lean
