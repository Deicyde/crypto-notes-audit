#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
cd "$out"
for f in Growth Intervals Bridge Countermodel; do
  cp "$here/$f.lean" .
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|run_tac|extern|implemented_by)([^[:alnum:]_]|$)' "$f.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true -o "$f.olean" "$f.lean" >> run.log 2>&1; then cat run.log; exit 1; fi
done
if grep -E 'sorryAx|error:|warning:' run.log; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' run.log)" -eq 24
diff -u "$here/expected.log" run.log
cat run.log
