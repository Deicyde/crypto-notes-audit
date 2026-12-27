#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the path of the pinned crypto-notes checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet HEAD -- notes/000174-random-3cnf-hard-for-res-parity/lean notes/000175-res-parity-interpolation/lean notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Use lake env or set LEAN_PATH to the pinned dependency build}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for name in Names InputCost Minimum Matched LineTime Equivalence; do
    echo "Checking $name" >> "$out/run.log"
    if [ "$name" = Names ]; then
        cp "$root/../note-174-bits/Names.lean" "$out/"
    else
        cp "$root/$name.lean" "$out/"
    fi
    # lake env can put the native Lean binary ahead of the elan proxy.
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
         -Dlinter.all=false -Dpp.fullNames=true -R "$out" -o "$out/$name.olean" "$out/$name.lean" >> "$out/run.log" 2>&1; then
        cat "$out/run.log"
        exit 1
    fi
done
cat "$out/run.log"
if grep -Eq 'sorryAx|uses .*sorry|error:' "$out/run.log"; then exit 1; fi
diff -u "$root/expected.log" "$out/run.log"
