#!/bin/sh
set -eu
repo=$(cd "${1:?supply the pinned source repository}" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
unset PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
export LEAN_PATH="$out"
cp "$here/Cutoff.lean" "$here/Answers.lean" .
python3 -B "$here/extract.py" "$repo"
for name in Cutoff Machine Answers; do
  if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$name.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -Dpp.fullNames=true -o "$name.olean" "$name.lean" >>actual.log 2>&1; then cat actual.log; exit 1; fi
done
if grep -E 'sorryAx|error:|warning:' actual.log; then exit 1; fi
test "$(grep -c 'depends on axioms:' actual.log)" -eq 19
diff -u "$here/expected.log" actual.log
cat actual.log
