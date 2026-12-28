#!/bin/sh
set -eu
src=$(cd "${1:?pass the pinned checkout root}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
note=notes/000194-wall-d2-counterexample
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- "$note"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:?set LEAN_PATH for the pinned Mathlib build}"
sed -n '11,50p' "$src/$note/lean/RelationGap/Definitions/Groups.lean" >"$out/group"
sed -n '15,54p' Representation.lean | cmp "$out/group" -
for f in Top Primes Orbit Compress Field Length Cycle Lower Representation Join Normal Small Descent Central Upper Regular Eight; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$f.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false \
     -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true \
     -DmaxHeartbeats=1000000 --tstack=65536 -o "$out/$f.olean" "$f.lean" >"$out/$f.log" 2>&1; then
    cat "$out/$f.log" >&2
    exit 1
  fi
  case "$f" in Compress|Lower|Representation) diff -u "$f.log" "$out/$f.log";; esac
  cat "$out/$f.log" >>"$out/reports"
done
test "$(wc -l <"$out/reports")" -eq 84
if grep -Ev "^'[^']+' depends on axioms: \[propext(, (Classical[.]choice, )?Quot[.]sound)?\]$" "$out/reports"; then exit 1; fi
diff -u expected.log "$out/reports"
python3 -I -B check.py >"$out/test"
diff -u check.log "$out/test"
cat "$out/reports" "$out/test"
