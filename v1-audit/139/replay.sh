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
python3 -I -B observable.py "$source_root" support >"$out/Support.lean"
python3 -I -B observable.py "$source_root" >"$out/Original.lean"
export LEAN_PATH="$out:$LEAN_PATH"
cd "$out"
check_lean -o Support.olean Support.lean
check_lean -o Original.olean Original.lean
check_lean "$here/Cone.lean" >Cone.log
diff -u "$here/Cone.log" Cone.log
for name in advice rounding batches parity
do
    python3 -I -B "$here/$name.py" >"$name.log"
    diff -u "$here/$name.log" "$name.log"
done
