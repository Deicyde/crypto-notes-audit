#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned upstream checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000141-simple-tractable-csp-algorithm/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run under lake env or set LEAN_PATH to the compiled pinned modules}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
cp "$here/Copies.lean" "$out/"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$out/Copies.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dpp.fullNames=true -R "$out" -o "$out/Copies.olean" \
  "$out/Copies.lean" > "$out/run.log" 2>&1; then cat "$out/run.log"; exit 1; fi
if grep -E 'sorryAx|error:|warning:' "$out/run.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")" -eq 16
diff -u "$here/expected.log" "$out/run.log"
cat "$out/run.log"
unset PYTHONOPTIMIZE
python3 -B "$here/check.py" > "$out/check.log"
diff -u "$here/check.log" "$out/check.log"
cat "$out/check.log"
python3 -B "$here/orbits.py" > "$out/orbits.log"
diff -u "$here/orbits.log" "$out/orbits.log"
cat "$out/orbits.log"
