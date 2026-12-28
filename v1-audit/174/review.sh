#!/bin/sh
set -eu
repo=$(CDPATH='' cd -- "${1:?Pass the pinned source checkout}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
root=notes/000017-index-of-encryption-and-complexity-notes/lean/shared
mkdir -p "$out/Shared/ProofSystems"
run_lean_check() {
    lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$out" "$@"
}
for mod in CNF Derivation ParityResolution
do
    name=Shared/ProofSystems/$mod
    git -C "$repo" show "$pin:$root/$name.lean" > "$out/$name.lean"
    run_lean_check -o "$out/$name.olean" "$out/$name.lean"
done
cp Verifier.lean "$out/"
run_lean_check "$out/Verifier.lean" > "$out/Verifier.log"
diff -u Verifier.log "$out/Verifier.log"
cat "$out/Verifier.log"
