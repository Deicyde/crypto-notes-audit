#!/bin/sh
set -eu
src="$(cd "$1" && pwd)"
cd "$(dirname "$0")"
deps="$src/notes/000017-index-of-encryption-and-complexity-notes/lean/shared"
toolchain=$(cat "$src/notes/000169-frege-superquadratic-lower-bound/lean/lean-toolchain")
build=$(mktemp -d "${TMPDIR:-/tmp}"/.lean-check.XXXXXXXX)
trap 'python3 -B -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$build"' EXIT
mkdir -p "$build/Shared/ProofSystems"
export LEAN_PATH="$build"
for f in CNF Derivation Frege FregeComplete
do
  lean "+$toolchain" --root="$deps" -o "$build/Shared/ProofSystems/$f.olean" "$deps/Shared/ProofSystems/$f.lean"
done
lean "+$toolchain" MovingSystem.lean
