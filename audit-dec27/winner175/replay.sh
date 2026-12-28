#!/bin/sh
set -eu
repo=$(CDPATH='' cd -- "${1:?Pass the checkout containing the pinned Git object}" && pwd)
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
unset PYTHONOPTIMIZE
python3 -B extract.py "$repo" > "$out/Pinned.lean"
cp Affine.lean Child.lean "$out/"
check() {
    if grep -En '(^|[^[:alnum:]_])(sorry|admit|unsafe|native_decide|sorryAx|extern|implemented_by|set_option)([^[:alnum:]_]|$)|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' "$out/$1.lean"; then exit 1; fi
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -DwarningAsError=true -Dpp.fullNames=true -R "$out" \
        -o "$out/$1.olean" "$out/$1.lean" > "$out/$1.log" 2>&1; then cat "$out/$1.log"; exit 1; fi
    if grep -E 'sorryAx|error:|warning:' "$out/$1.log"; then exit 1; fi
    if [ "$2" -gt 0 ]; then
        test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/$1.log")" -eq "$2"
        diff -u "$1.log" "$out/$1.log"
        cat "$out/$1.log"
    fi
}
check Pinned 0
check Affine 5
check Child 9
python3 -B learn.py > "$out/learn.log"
diff -u learn.log "$out/learn.log"
cat "$out/learn.log"
