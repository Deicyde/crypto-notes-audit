#!/bin/sh
set -eu
repo=$(cd "${1:?supply the source repository}" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
unset PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
export LEAN_PATH="$out"
cp "$here/../digits158/Cutoff.lean" "$here/Blocks.lean" "$here/Predict.lean" "$here/Same.lean" "$here/Bridge.lean" .
python3 -B "$here/extract.py" "$repo" >actual.log
for name in Machine Circuit Blocks Size Predict Same Cutoff Bridge; do
  if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option)([^[:alnum:]_]|$)' "$name.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -Dpp.fullNames=true -o "$name.olean" "$name.lean" >>actual.log 2>&1; then cat actual.log; exit 1; fi
done
if grep -E 'sorryAx|error:|warning:' actual.log; then exit 1; fi
test "$(grep -c 'depends on axioms:' actual.log)" -eq 39
diff -u "$here/expected.log" actual.log
cat actual.log
