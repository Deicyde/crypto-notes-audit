#!/bin/sh
# Run from the archive or checkout. Leave the upstream source unchanged.
set -eu
src=$(cd "${1:?usage: sh run.sh /path/to/crypto-notes}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in */*.lean */*.py; do
    case "$f" in
        *.lean) lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false "$f" > "$tmp/actual" ;;
        *.py) python3 -B "$f" "$src" > "$tmp/actual" ;;
    esac
    diff -u "${f%.*}.log" "$tmp/actual"
    printf 'Matched %s\n' "$f"
done
