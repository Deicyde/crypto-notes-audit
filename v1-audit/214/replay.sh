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
    lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -Dlinter.all=false -DwarningAsError=true "$@"
}
python3 -I -B combine.py "$source_root" >"$out/Combined.lean"
python3 -I -B downstream.py "$source_root" >"$out/Downstream.lean"
export LEAN_PATH="$out:$LEAN_PATH"
cd "$out"
check_lean -o Combined.olean Combined.lean
check_lean "$here/Extraction.lean" >Extraction.log
diff -u "$here/Extraction.log" Extraction.log
check_lean Downstream.lean >chain.log
diff -u "$here/chain.log" chain.log
