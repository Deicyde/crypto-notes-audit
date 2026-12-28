#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
src=$(CDPATH='' cd -- "${1:?Pass the pinned checkout root}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000219-polyhedron-diameter-bound/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run under lake env with PolyhedronDiameter.Main available}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for name in Planar Hall Route Count Cycle Product Source Triple Diameter; do
  cp "$here/$name.lean" "$out/"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$out/$name.lean";then exit 1;fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=65536 -DmaxHeartbeats=1600000 \
      -Dpp.fullNames=true -o "$out/$name.olean" "$out/$name.lean" >"$out/$name.log" 2>&1; then
    cat "$out/$name.log" >&2
    exit 1
  fi
  if grep -E 'sorryAx|uses .*sorry|error[:(]|warning:' "$out/$name.log";then exit 1;fi
  test "$(grep -c '^#print axioms ' "$out/$name.lean")" -eq "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/$name.log")"
  cat "$out/$name.log" >>"$out/combined.log"
done
diff -u "$here/expected.log" "$out/combined.log"
python3 -I -B "$here/polygon.py" >"$out/boxes.log"
python3 -I -B "$here/cycle.py" >"$out/polygon-cases.log"
diff -u "$here/boxes.log" "$out/boxes.log"
diff -u "$here/polygon-cases.log" "$out/polygon-cases.log"
cat "$out/combined.log" "$out/boxes.log" "$out/polygon-cases.log"
