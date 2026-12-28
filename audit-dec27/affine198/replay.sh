#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned crypto-notes checkout}" && pwd)
cd "$here"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
for name in Reuse Threshold; do
    cp "$name.lean" "$out/"
    if grep -En '(^|[^[:alnum:]_])(sorry|admit|unsafe|native_decide|sorryAx|extern|implemented_by|set_option|axiom)([^[:alnum:]_]|$)' "$out/$name.lean"; then exit 1; fi
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -Dexponentiation.threshold=20000 \
        -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true \
        -R "$out" -o "$out/$name.olean" "$out/$name.lean" >> "$out/run.log" 2>&1
    then cat "$out/run.log"; exit 1; fi
done
if grep -E 'sorryAx|error:|warning:' "$out/run.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")" -eq 14
diff -u expected.log "$out/run.log"
python3 -I -B check.py "$repo" > "$out/python.log"
diff -u expected-python.log "$out/python.log"
cat "$out/run.log"
