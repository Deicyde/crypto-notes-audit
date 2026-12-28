#!/bin/sh
set -eu
: "${LEAN_PATH:?Supply an absolute LEAN_PATH for the upstream Mathlib revision.}"
source_root=$(cd "${1:?Supply the upstream checkout.}" && pwd)
cd "$(dirname "$0")"
here=$PWD
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
check_lean() {
    lean +leanprover/lean4:v4.34.1 -j1 --tstack=65536 -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -Dlinter.all=false -DwarningAsError=true "$@"
}
export LEAN_PATH="$out:$LEAN_PATH"
cd "$out"
python3 -I -B "$here/diameter.py" "$source_root" base >Support.lean
check_lean -o Support.olean Support.lean
for name in Original Revised
do
    mode=$(echo "$name" | tr A-Z a-z)
    python3 -I -B "$here/diameter.py" "$source_root" "$mode" >"$name.lean"
    check_lean "$name.lean" >"$name.log"
    diff -u "$here/$name.log" "$name.log"
done
for name in marked fingerprints shared charges
do
    python3 -I -B "$here/$name.py" >"$name.log"
    diff -u "$here/$name.log" "$name.log"
done
