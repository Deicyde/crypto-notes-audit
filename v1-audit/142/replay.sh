#!/bin/sh
# Run with an absolute LEAN_PATH for the pinned Mathlib dependencies.
set -eu
: "${LEAN_PATH:?Set LEAN_PATH for the upstream Mathlib revision.}"
source_root=$(cd "${1:?Supply the upstream checkout.}" && pwd)
cd "$(dirname "$0")"
here=$PWD
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
check_lean() {
    lean +leanprover/lean4:v4.34.1 -j1 --tstack=65536 -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -Dlinter.all=false -DwarningAsError=true "$@"
}
python3 -I -B knots.py "$source_root" >"$out/Knot.lean"
cat Alphabets.lean >>"$out/Knot.lean"
cd "$out"
check_lean Knot.lean >Alphabets.log
diff -u "$here/Alphabets.log" Alphabets.log
for name in loops fixed marked
do
    python3 -I -B "$here/$name.py" >"$name.log"
    diff -u "$here/$name.log" "$name.log"
done
