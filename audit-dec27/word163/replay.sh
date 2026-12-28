#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned upstream checkout}" && pwd)
: "${LEAN_PATH:?Run under lake env or set LEAN_PATH to the matching Mathlib environment}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -B "$here/extract.py" "$repo" > "$out/Test.lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by)([^[:alnum:]_]|$)' "$out/Test.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true -DwarningAsError=true -R "$out" "$out/Test.lean" > "$out/run.log" 2>&1; then
    cat "$out/run.log"; exit 1
fi
if grep -E 'sorryAx|error:|warning:' "$out/run.log"; then cat "$out/run.log"; exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")" -eq 12
diff -u "$here/expected.log" "$out/run.log"
cat "$out/run.log"
