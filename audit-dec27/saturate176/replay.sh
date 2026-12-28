#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
source=$(CDPATH='' cd -- "${1:?Pass the upstream checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$source" rev-parse HEAD)" = "$pin"
git -C "$source" diff --quiet "$pin" -- notes/000176-lovasz-schrijver-exponential-length/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run under lake env with the pinned ToNodes module built}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
cp "$here/Simulation.lean" "$out/"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by)([^[:alnum:]_]|$)' "$out/Simulation.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DwarningAsError=true -Dpp.fullNames=true -R "$out" -o "$out/Simulation.olean" \
  "$out/Simulation.lean" >"$out/run.log" 2>&1; then cat "$out/run.log"; exit 1; fi
if grep -Ev "^'LSLowerBound\.Saturate176\.[[:alnum:]_]+' depends on axioms: \[propext, Classical.choice, Quot.sound\]$" "$out/run.log"; then exit 1; fi
test "$(grep -c 'depends on axioms:' "$out/run.log")" -eq 36
diff -u "$here/expected.log" "$out/run.log"
cat "$out/run.log"
