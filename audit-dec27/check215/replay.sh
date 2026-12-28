#!/bin/sh
set -eu
src=$(cd "${1:?path to crypto-notes checkout}" && pwd)
cd "$(dirname "$0")"
: "${LEAN_PATH:?Use the Lean path from the pinned Mathlib or project Lake build}"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
dir=notes/000215-modulo-orientations-from-networks/lean/CircularFlows
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
git -C "$src" show "$pin:$dir/Definitions.lean" > "$out/defs"
git -C "$src" show "$pin:$dir/Statements.lean" > "$out/statement"
{ sed -n '138,151p' "$out/defs"; echo; sed -n '187,191p' "$out/statement"; } > "$out/original"
sed -n '/^variable {ι κ : Type}/,/^    CoversSpace ((d \/ N : ℝ)/p' Cover.lean > "$out/copied"
diff -u "$out/original" "$out/copied"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern)([^[:alnum:]_]|$)' Cover.lean; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true Cover.lean > "$out/actual.log" 2>&1; then
    cat "$out/actual.log"
    exit 1
fi
if grep -E 'sorryAx|uses .*sorry|warning:|error:' "$out/actual.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/actual.log")" -eq 6
diff -u expected.log "$out/actual.log"
cat "$out/actual.log"
