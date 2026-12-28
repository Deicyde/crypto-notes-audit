#!/bin/sh
# Supply the pinned checkout, and optionally the directory of the 20 prior numerical builds.
set -eu
: "${LEAN_PATH:?Set LEAN_PATH to the absolute Mathlib and dependency paths for the pinned checkout.}"
root=$(cd "${1:?Supply a git checkout of anthropics/crypto-notes.}" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
numbers="$out"
if test "$#" -gt 1; then numbers=$(cd "$2" && pwd); fi
cd "$out"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
python3 -I -B "$here/transfer.py" "$root" cache >list
while read -r name; do
    file=$(printf '%s' "$name" | tr . /)
    mkdir -p "$(dirname "$file")"
    git -C "$root" show "$pin:notes/000216-cubic-bisection-tree-bound/lean/$file.lean" >"$file.lean"
    if test "$numbers" = "$out"; then
        LEAN_PATH="$out" lean -j1 --tstack=65536 -DmaxHeartbeats=0 -DmaxRecDepth=100000 -DElab.async=false \
            -o "$file.olean" "$file.lean"
    else
        cmp "$file.lean" "$numbers/$file.lean"
        test -s "$numbers/$file.olean"
    fi
done <list
python3 -I -B "$here/transfer.py" "$root" check >Check.lean
LEAN_PATH="$numbers:$LEAN_PATH" lean -j1 --tstack=65536 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dlinter.all=false -DwarningAsError=true Check.lean >Check.log || { head -60 Check.log; exit 1; }
diff -u "$here/Check.log" Check.log
for n in loops fibers locality reads; do
    python3 -I -B "$here/$n.py" >"$n.log"
    diff -u "$here/$n.log" "$n.log"
done
