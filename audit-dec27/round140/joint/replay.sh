#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "${1:?Pass the pinned upstream checkout}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000140-aaronson-ambainis-proof/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run with pinned Mathlib dependencies in lake env}"
unset PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -I -B ../upper/extract.py "$src" ../upper/Upper Exact > "$out/Check.lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|implemented_by|set_option|partial)([^[:alnum:]_]|$)' "$out/Check.lean"; then exit 1; fi
if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
   -DwarningAsError=true -Dpp.fullNames=true -DmaxHeartbeats=900000 -R "$out" "$out/Check.lean" > "$out/lean.log" 2>&1; then
    cat "$out/lean.log"; exit 1
fi
if grep -E 'sorryAx|error:|warning:' "$out/lean.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/lean.log")" -eq 16
diff -u expected.log "$out/lean.log"
python3 -I -B check.py > "$out/test.log"
diff -u expected-python.log "$out/test.log"
python3 -I -B three.py > "$out/three.log"
diff -u three.log "$out/three.log"
cat "$out/lean.log" "$out/test.log" "$out/three.log"
