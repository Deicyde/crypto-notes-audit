#!/usr/bin/env bash
set -eu
test -n "$SOURCE_ROOT"
test "$(git -C "$SOURCE_ROOT" rev-parse HEAD)" = a9d52cd52f439085d5bcb306a8c318cd258878e9
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
root="$SOURCE_ROOT/notes/000017-index-of-encryption-and-complexity-notes/lean/shared"
mkdir -p "$out/Shared/ProofSystems"
compile_parity_check() {
  lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$@"
}
for mod in CNF Derivation ParityResolution; do
  name=Shared/ProofSystems/$mod
  test -z "$(git -C "$SOURCE_ROOT" status --porcelain -- "$root/$name.lean")"
  compile_parity_check -R "$root" -o "$out/$name.olean" "$root/$name.lean"
done
compile_parity_check Restrict.lean
