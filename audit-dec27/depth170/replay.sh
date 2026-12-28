#!/bin/sh
set -eu
repo=$(CDPATH='' cd -- "${1:?Pass the checkout containing the pinned Git object}" && pwd)
cd "$(dirname "$0")"
: "${LEAN_PATH:?Run under the pinned Mathlib lake env}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
base=notes/000017-index-of-encryption-and-complexity-notes/lean/shared
export LEAN_PATH="$out:$LEAN_PATH"
unset PYTHONOPTIMIZE
check() {
    if grep -En '(^|[^[:alnum:]_])(sorry|admit|unsafe|native_decide|sorryAx|extern|implemented_by|set_option)([^[:alnum:]_]|$)|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' "$out/$1.lean"; then exit 1; fi
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -Dlinter.all=false -DwarningAsError=true -Dpp.fullNames=true -R "$out" \
        -o "$out/$1.olean" "$out/$1.lean" > "$out/$1.log" 2>&1; then cat "$out/$1.log"; exit 1; fi
    if grep -E 'sorryAx|error:|warning:' "$out/$1.log"; then exit 1; fi
    if [ "$2" -gt 0 ]; then
        test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/$1.log")" -eq "$2"
        diff -u "$1.log" "$out/$1.log"
        cat "$out/$1.log"
    fi
}
mkdir -p "$out/Shared/ProofSystems"
for file in CNF Derivation Resolution; do
    path="Shared/ProofSystems/$file"
    git -C "$repo" show "$pin:$base/$path.lean" > "$out/$path.lean"
    check "$path" 0
done
python3 -B extract.py "$repo" "$out/Pinned.lean"
cp Track.lean Pad.lean "$out/"
check Pinned 0
check Track 11
check Pad 6
python3 -B boards.py > "$out/boards.log"
diff -u boards.log "$out/boards.log"
cat "$out/boards.log"
