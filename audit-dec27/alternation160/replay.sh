#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned upstream checkout}" && pwd)
audit=$(CDPATH='' cd -- "${2:-$here/../..}" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
python3 -B "$here/extract.py" "$repo" "$audit" > "$out/Table.lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by)([^[:alnum:]_]|$)' "$out/Table.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true -DwarningAsError=true -R "$out" "$out/Table.lean" > "$out/run.log" 2>&1; then
    cat "$out/run.log"; exit 1
fi
if grep -E 'sorryAx|error:|warning:' "$out/run.log"; then cat "$out/run.log"; exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")" -eq 13
diff -u "$here/expected.log" "$out/run.log"
cat "$out/run.log"
