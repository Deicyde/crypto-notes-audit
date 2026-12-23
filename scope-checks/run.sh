#!/bin/sh
# Usage: sh run.sh /path/to/crypto-notes
set -eu
src=$(cd "${1:?supply the upstream checkout}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000185-minimum-bisection-no-ptas notes/000195-lueck-approximation-fails
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
verify() {
    expected=$1
    shift
    "$@" > "$tmp/actual"
    diff -u "$expected" "$tmp/actual"
    printf 'Matched %s\n' "$expected"
}
verify 160/PinnedFloor.log python3 160/check_pinned.py "$src"
verify 185/cube_offsets.log python3 185/cube_offsets.py "$src"
verify 185/ideal_gadget.log python3 185/ideal_gadget.py "$src"
verify 185/RepeatedCorners.log lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false 185/RepeatedCorners.lean
verify 195/Nonedges.log lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false 195/Nonedges.lean
