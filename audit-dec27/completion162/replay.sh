#!/bin/sh
set -eu
repo=$(cd "${1:?supply the pinned source repository}" && pwd)
cd "$(dirname "$0")"
: "${LEAN_PATH:?run via lake env in the note 17 project}"
unset PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
cp Completion.lean Sentinel.lean extract.py "$out/"
python3 -B "$out/extract.py" "$repo"
for file in Core Sentinel; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$out/$file.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -Dpp.fullNames=true -o "$out/$file.olean" "$out/$file.lean" >>"$out/actual.log" 2>&1; then cat "$out/actual.log"; exit 1; fi
done
if grep -E 'sorryAx|error:|warning:' "$out/actual.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/actual.log")" -eq 20
diff -u expected.log "$out/actual.log"
python3 -B coordinates.py >"$out/coordinates.log"
diff -u coordinates.log "$out/coordinates.log"
cat "$out/actual.log" "$out/coordinates.log"
