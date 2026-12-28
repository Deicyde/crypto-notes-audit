#!/bin/sh
set -eu
repo=$(CDPATH='' cd -- "${1:?Supply a repository containing the pinned source}" && pwd)
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
base=notes/000017-index-of-encryption-and-complexity-notes/lean/shared
export LEAN_PATH="$out"
unset PYTHONOPTIMIZE
check_file() {
    if grep -En '(^|[^[:alnum:]_])(sorry|admit|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' "$1"; then exit 1; fi
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -DwarningAsError=true -Dpp.fullNames=true -R "$out" -o "${1%.lean}.olean" "$1" > "$2" 2>&1; then
        cat "$2"; exit 1
    fi
    if grep -E 'sorryAx|error:|warning:' "$2"; then exit 1; fi
}
for file in CNF Derivation Derivation/Basic Resolution Resolution/Basic ParityResolution ParityResolution/Basic; do
    name="Shared/ProofSystems/$file.lean"
    mkdir -p "$out/$(dirname "$name")"
    git -C "$repo" show "$pin:$base/$name" > "$out/$name"
    check_file "$out/$name" "$out/library.log"
done
for file in Floor Pairs; do
    cp "$file.lean" "$out/"
    check_file "$out/$file.lean" "$out/$file.log"
    test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/$file.log")" -eq 10
    diff -u "$file.log" "$out/$file.log"
    cat "$out/$file.log"
done
python3 -B counts.py > "$out/counts.log"
diff -u counts.log "$out/counts.log"
cat "$out/counts.log"
