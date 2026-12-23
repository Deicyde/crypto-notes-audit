#!/bin/bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "${1:?Pass the upstream Git checkout}" && pwd)"
audit="$(cd "${2:-$here/../..}" && pwd)"
note="$root/notes/000162-ram-time-in-less-space/lean/RamSpace"
shared="$root/notes/000017-index-of-encryption-and-complexity-notes/lean/shared"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$root" rev-parse HEAD)" = "$pin"
git -C "$root" diff --quiet "$pin" -- "$note/Definitions.lean" "$note/AnyOperations/Statement.lean" "$shared/Shared/Complexity/Definitions/TuringMachine.lean" "$shared/Shared/Complexity/Definitions/WordRAM.lean"
cd "$here"
build="$(mktemp -d "$here/replay.XXXXXXXX")"
trap 'rm -rf "$build"' EXIT
mkdir -p "$build/Shared/Complexity/Definitions"
export LEAN_PATH="$build"
runlean() { lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false "$@"; }
for item in WordRAM TuringMachine; do
  rel="Shared/Complexity/Definitions/$item"
  runlean -R "$shared" -o "$build/$rel.olean" "$shared/$rel.lean"
done
runlean -R "$audit/follow-up" -o "$build/RamChecks.olean" "$audit/follow-up/RamChecks.lean"
{
  cat "$here/Prefix.lean.in"
  printf '\n'
  sed -n '14,21p;26,28p;39,42p;120,138p' "$note/Definitions.lean"
  printf '\nnamespace RamSpace.AnyOperations\nopen Complexity\n'
  sed -n '14,87p' "$note/AnyOperations/Statement.lean"
  printf '\nend RamSpace.AnyOperations\n'
  cat "$here/Proof.lean.in"
} > "$build/WidthSeparation.lean"
cmp "$build/WidthSeparation.lean" "$here/WidthSeparation.lean"
runlean "$here/WidthSeparation.lean"
