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
python3 -I -B bundle.py "$source_root" >"$out/Original.lean"
python3 -I -B inputs.py "$source_root" >"$out/Measure.lean"
cat Transfer.lean >>"$out/Measure.lean"
export LEAN_PATH="$out:$LEAN_PATH"
cd "$out"
check_lean -o Original.olean Original.lean
check_lean "$here/Threshold.lean" >Threshold.log
diff -u "$here/Threshold.log" Threshold.log
check_lean Measure.lean >Transfer.log
diff -u "$here/Transfer.log" Transfer.log
for name in few many address measure rational carry fixing
do
    python3 -I -B "$here/$name.py" >"$name.log"
    diff -u "$here/$name.log" "$name.log"
done
