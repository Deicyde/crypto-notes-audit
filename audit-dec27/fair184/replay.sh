#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
for name in Allocation Rows Retain; do
  cp "$here/$name.lean" .
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$name.lean"; then exit 1; fi
  if ! LEAN_PATH="$out" elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false \
    -DrelaxedAutoImplicit=false -Dpp.fullNames=true -o "$name.olean" "$name.lean" >>reports 2>&1; then
      cat reports
      exit 1
  fi
done
if grep -E 'sorryAx|error:|warning:' reports; then exit 1; fi
test "$(grep -c 'depends on axioms:' reports)" -eq 19
diff -u "$here/expected.log" reports
python3 -B "$here/sample.py" >finite
diff -u "$here/sample.log" finite
cat reports finite
