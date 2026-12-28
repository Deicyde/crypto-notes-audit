#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the path to the crypto-notes checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
base=notes/000017-index-of-encryption-and-complexity-notes/lean/shared
out=$(mktemp -d "$here/.test.XXXXXX")
trap 'rm -rf "$out"' EXIT
cd "$out"
compile() {
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac)([^[:alnum:]_]|$)' "$1.lean"; then exit 1; fi
  elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true -o "$1.olean" "$1.lean"
}
if [ "${2:-extract}" = native ]; then
  : "${LEAN_PATH:?Provide the precompiled pinned shared modules and Mathlib on LEAN_PATH}"
  test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
  git -C "$repo" diff --quiet HEAD -- "$base/Shared/Complexity/Definitions/Encoding.lean" "$base/Shared/ProofSystems/CNF.lean"
else
  export LEAN_PATH="$out"
  mkdir -p Shared/ProofSystems Shared/Complexity/Definitions
  git -C "$repo" show "$pin:$base/Shared/ProofSystems/CNF.lean" > Shared/ProofSystems/CNF.lean
  sh "$here/../names174/tape.sh" "$repo" > Shared/Complexity/Definitions/Encoding.lean
  compile Shared/ProofSystems/CNF
  compile Shared/Complexity/Definitions/Encoding
fi
cp "$here/Tape.lean" .
compile Tape
