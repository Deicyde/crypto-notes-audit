#!/usr/bin/env bash
set -euo pipefail
: "${SOURCE_ROOT:?Path to the pinned crypto-notes source checkout}"
: "${LEAN_PATH:?Set LEAN_PATH to the built Mathlib 4.34.1 search path}"
test "$(git -C "$SOURCE_ROOT" rev-parse HEAD)" = a9d52cd52f439085d5bcb306a8c318cd258878e9
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
out=$(mktemp -d "${TMPDIR:-/tmp}/finite201.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
lean_cmd=(lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false)
for f in Shared/Algebra/Hamming Shared/Algebra/Codes/Defs DelsarteLimit/Definitions DelsarteLimit/Statements; do
    case "$f" in
       Shared/*) src="$SOURCE_ROOT/notes/000017-index-of-encryption-and-complexity-notes/lean/shared";;
       *) src="$SOURCE_ROOT/notes/000201-delsarte-lp-limit/lean";;
    esac
    test -z "$(git -C "$SOURCE_ROOT" status --porcelain -- "$src/$f.lean")"
    mkdir -p "$out/$(dirname "$f")"
    "${lean_cmd[@]}" -R "$src" -o "$out/$f.olean" "$src/$f.lean"
done
"${lean_cmd[@]}" FiniteLP.lean > "$out/FiniteLP.log"
diff -u FiniteLP.log "$out/FiniteLP.log"
echo "FiniteLP Lean checks matched"
