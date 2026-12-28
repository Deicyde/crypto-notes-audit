#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass a checkout containing the pinned Git object}" && pwd)
: "${LEAN_PATH:?Run with the pinned Mathlib environment on the search path}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
python3 -I -B "$here/extract.py" "$repo" > "$out/Compiled.lean"
for name in Window Arrival Fourier Kernel Energy Rotate Compiled; do
  if [ "$name" != Compiled ];then cp "$here/$name.lean" "$out";fi
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' "$out/$name.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true -o "$out/$name.olean" "$out/$name.lean" >> "$out/run.log" 2>&1; then cat "$out/run.log";exit 1;fi
done
if grep -E 'sorryAx|error:|warning:' "$out/run.log";then exit 1;fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")" -eq 39
diff -u "$here/expected.log" "$out/run.log"
python3 -I -B "$here/finite.py" > "$out/python.log"
diff -u "$here/finite.log" "$out/python.log"
cat "$out/run.log" "$out/python.log"
