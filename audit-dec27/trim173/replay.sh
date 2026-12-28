#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
src=$(CDPATH='' cd -- "${1:?Pass the pinned checkout root}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000173-frege-depth-hierarchy/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Set LEAN_PATH for the pinned Mathlib, DepthHierarchy and Shared modules}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -I -B "$here/assemble.py" >"$out/Combined.lean"
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DautoImplicit=false \
    -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true \
    -DmaxHeartbeats=1500000 --tstack=65536 -o "$out/Combined.olean" "$out/Combined.lean" \
    >"$out/run.log" 2>&1; then
  cat "$out/run.log" >&2
  exit 1
fi
if grep -E 'sorryAx|uses .*sorry|error:|warning:' "$out/run.log"; then exit 1; fi
test "$(grep -c '^#print axioms ' "$out/Combined.lean")" -eq "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")"
diff -u "$here/expected.log" "$out/run.log"
cat "$out/run.log"
