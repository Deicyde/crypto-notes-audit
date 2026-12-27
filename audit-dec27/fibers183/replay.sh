#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
export LEAN_PATH="$out"
for m in Aggregate Digits Normalized Palette Energy Distance; do
  cp "$here/$m.lean" .
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$m.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -Dpp.fullNames=true -o "$m.olean" "$m.lean" >> reports 2>&1; then cat reports; exit 1; fi
done
if grep -E 'sorryAx|error:|warning:' reports; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' reports)" -eq 21
diff -u "$here/expected.log" reports
python3 -B "$here/test.py" > finite
diff -u "$here/test.log" finite
cat reports finite
