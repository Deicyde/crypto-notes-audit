#!/usr/bin/env bash
set -euo pipefail
: "${SOURCE_ROOT:?Path to pinned sources}"
: "${LEAN_PATH:?Mathlib and dependency paths}"
test "$(git -C "$SOURCE_ROOT" rev-parse HEAD)" = a9d52cd52f439085d5bcb306a8c318cd258878e9
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
leanc=(lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false)
for f in Shared/Probability/Definitions Shared/Cryptography/Definitions/Queries RealLDC/Definitions RealLDC/Statements; do
    case "$f" in
      Shared/*) src="$SOURCE_ROOT/notes/000017-index-of-encryption-and-complexity-notes/lean/shared";;
      *) src="$SOURCE_ROOT/notes/000206-real-ldc-superpolynomial-length/lean";;
    esac
    test -z "$(git -C "$SOURCE_ROOT" status --porcelain -- "$src/$f.lean")"
    mkdir -p "$out/$(dirname "$f")"
    "${leanc[@]}" -R "$src" -o "$out/$f.olean" "$src/$f.lean"
done
"${leanc[@]}" Bound.lean | diff -u Bound.log -
