#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned crypto-notes checkout}" && pwd)
: "${LEAN_PATH:?Run with the five pinned Shared modules and Mathlib on the search path}"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000017-index-of-encryption-and-complexity-notes/lean/shared \
  notes/000156-ma-not-fixed-polynomial-size/lean
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -B "$src/extract.py" "$repo" > "$out/Review.lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|implemented_by|set_option|run_tac|partial)([^[:alnum:]_]|$)' "$out/Review.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true -R "$out" -o "$out/Review.olean" "$out/Review.lean" > "$out/run.log" 2>&1; then
    cat "$out/run.log"
    exit 1
fi
if grep -E 'sorryAx|error:|warning:' "$out/run.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")" -eq 13
diff -u "$src/expected.log" "$out/run.log"
cat "$out/run.log"
unset PYTHONOPTIMIZE
python3 -B "$src/example.py" > "$out/example.log"
diff -u "$src/example.log" "$out/example.log"
cat "$out/example.log"
