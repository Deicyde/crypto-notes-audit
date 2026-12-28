#!/bin/sh
# Use the pinned project Mathlib revision and the Git object named in bases.py.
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
python3 -I -B bases.py "$source_root" >"$out/Original.lean"
export LEAN_PATH="$out:$LEAN_PATH"
cd "$out"
check_lean -o Original.olean Original.lean
check_lean "$here/Short.lean" >Short.log
diff -u "$here/Short.log" Short.log
for name in period exchange fibers odd
do
    python3 -I -B "$here/$name.py" >"$name.log"
    diff -u "$here/$name.log" "$name.log"
done
