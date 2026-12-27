#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
export LEAN_PATH="$out"
for f in Ring Twist Slots Independence; do
  cp "$here/$f.lean" .
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$f.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -o "$f.olean" "$f.lean" >> checked.log 2>&1; then cat checked.log; exit 1; fi
done
if grep -E 'sorryAx|warning:|error:' checked.log; then exit 1; fi
test "$(grep -c 'depends on axioms:' checked.log)" -eq 24
diff -u "$here/expected.log" checked.log
python3 -B "$here/dimension.py" > dimension.log
diff -u "$here/dimension.log" dimension.log
cat checked.log dimension.log
