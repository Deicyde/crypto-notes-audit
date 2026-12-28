#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the crypto-notes checkout as the first argument}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
base=notes/000017-index-of-encryption-and-complexity-notes/lean/shared
git -C "$repo" cat-file -e "$pin^{commit}"
temp=$(mktemp -d)
out=$(CDPATH='' cd -- "$temp" && pwd)
trap 'rm -rf "$out"' EXIT
cd "$out"
export LEAN_PATH="$out"
compile() {
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|unsafe|native_decide|sorryAx|set_option|extern|implemented_by)([^[:alnum:]_]|$)|^[[:space:]]*axiom[[:space:]]' "$1.lean"; then exit 1; fi
  if ! lean +leanprover/lean4:v4.34.1 -j1 -DwarningAsError=true -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -Dpp.fullNames=true -o "$1.olean" "$1.lean" >>reports 2>&1; then
    cat reports
    exit 1
  fi
}
for path in ProofSystems/CNF ProofSystems/Derivation ProofSystems/Derivation/Basic \
    ProofSystems/Resolution ProofSystems/Resolution/Basic ProofSystems/ParityResolution \
    ProofSystems/ParityResolution/Basic Complexity/Definitions/TuringMachine; do
  mkdir -p "Shared/$(dirname "$path")"
  git -C "$repo" show "$pin:$base/Shared/$path.lean" > "Shared/$path.lean"
  compile "Shared/$path"
done
sh "$root/tape.sh" "$repo" >Tape.lean
sh "$root/sparseClock.sh" "$repo" >Timing.lean
compile Tape
compile Timing
for module in Relabel Supply Sparse Clock; do
  cp "$root/$module.lean" .
  compile "$module"
done
if grep -E 'sorryAx|warning:|error:' reports; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' reports)" -eq 31
diff -u "$root/expected.log" reports
cat reports
