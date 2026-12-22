#!/bin/bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "${1:-$here/../../source}" && pwd)"
src="$repo/notes/000165-ram-nondeterministic-linear-time/lean"
shared="$repo/notes/000017-index-of-encryption-and-complexity-notes/lean/shared"
tmp="$(mktemp -d "${TMPDIR:-/tmp}/note165-check.XXXXXXXX")"
trap 'rm -rf "$tmp"' EXIT
cd "$src"
export LEAN_PATH="$tmp"
mkdir -p "$tmp/Shared/Complexity/Definitions"
lean -j1 -DautoImplicit=false --root="$shared" -o "$tmp/Shared/Complexity/Definitions/WordRAM.olean" \
  "$shared/Shared/Complexity/Definitions/WordRAM.lean"
{
  cat "$here/Prefix.lean.in"
  sed -n '25,39p' "$shared/Shared/Complexity/Definitions/WordMachine.lean"
  printf '\nend Machine\nend Complexity.WordRAM\nnamespace RamLinearTime\nopen Complexity.WordRAM\n'
  sed -n '25,31p' RamLinearTime/Definitions.lean
  cat "$here/Body.lean.in"
  sed -n '41,44p' RamLinearTime/Statements.lean
  cat "$here/Proof.lean.in"
} > "$tmp/LibraryCheck.lean"
lean -j1 -DautoImplicit=false "$tmp/LibraryCheck.lean"
if [[ "${2:-}" == "--save" ]]; then cp "$tmp/LibraryCheck.lean" "$here/LibraryCheck.lean"; fi
if [[ -f "$here/LibraryCheck.lean" ]]; then cmp "$tmp/LibraryCheck.lean" "$here/LibraryCheck.lean"; fi
