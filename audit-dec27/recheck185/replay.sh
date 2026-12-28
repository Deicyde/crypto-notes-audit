#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
: "${LEAN_PATH:?Run under lake env in the pinned Mathlib project}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for name in Menu Slots; do
  cp "$here/$name.lean" "$out/"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$out/$name.lean"; then exit 1; fi
  if grep '^import ' "$out/$name.lean" | grep -Ev '^import (Mathlib\.[A-Za-z.]+|Std)$'; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true -R "$out" -o "$out/$name.olean" \
    "$out/$name.lean" >>"$out/reports" 2>&1; then cat "$out/reports"; exit 1; fi
done
if grep -Ev "^'Recheck185\.[[:alnum:]_]+' depends on axioms: \[(propext|Quot\.sound|propext, (Classical\.choice, )?Quot\.sound)\]$" "$out/reports"; then exit 1; fi
test "$(grep -c 'depends on axioms:' "$out/reports")" -eq 21
diff -u "$here/expected.log" "$out/reports"
python3 -I -B "$here/check.py" >"$out/finite"
diff -u "$here/check.log" "$out/finite"
cat "$out/reports"
