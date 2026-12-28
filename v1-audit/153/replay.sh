#!/bin/sh
# Use the project's Mathlib dependencies and the upstream Git object named in clique.py.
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
python3 -I -B clique.py "$source_root" attribute >"$out/Support.lean"
python3 -I -B clique.py "$source_root" >"$out/Original.lean"
export LEAN_PATH="$out:$LEAN_PATH"
cd "$out"
check_lean -o Support.olean Support.lean
check_lean -o Original.olean Original.lean >Original.log 2>&1 || { cat Original.log; exit 1; }
diff -u "$here/Original.log" Original.log
check_lean "$here/Uniform.lean" >Uniform.log
diff -u "$here/Uniform.log" Uniform.log
for name in degree gates pieces packing
do
    python3 -I -B "$here/$name.py" >"$name.log"
    diff -u "$here/$name.log" "$name.log"
done
