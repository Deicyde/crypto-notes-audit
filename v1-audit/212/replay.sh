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
for name in Rings Operators Trip ShortOperators ShortTrip
do
    python3 -I -B "$here/collect.py" "$source_root" "$name" >"$name.lean"
    check_lean -o "$name.olean" "$name.lean"
done
for name in Original Revised
do
    python3 -I -B "$here/collect.py" "$source_root" "$name" trace >"View$name.lean"
    check_lean "View$name.lean" >"$name.log"
    diff -u "$here/$name.log" "$name.log"
done
python3 -I -B "$here/collect.py" "$source_root" Isolated >Isolated.lean
check_lean Isolated.lean >Isolated.log
diff -u "$here/Isolated.log" Isolated.log
for name in fields count
do
    python3 -I -B "$here/$name.py" >"$name.log"
    diff -u "$here/$name.log" "$name.log"
done
