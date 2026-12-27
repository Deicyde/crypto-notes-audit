#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the path of the pinned crypto-notes checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet HEAD -- notes/000160-circuit-size-to-depth/lean notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Use lake env or set LEAN_PATH to the pinned dependency build}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for name in SlotsMachine FreshPadding PairEnd TimedPad PaddedFormat DomainTrial DomainStage DomainBridge Thin OriginalShape Piece Combine Alternation PrintStrict StrictReduction StrictBound Scope UniversalFirst First Partial Sparse; do
    echo "Checking $name" >> "$out/run.log"
    if [ -f "$root/$name.lean" ]; then
        cp "$root/$name.lean" "$out/"
    else
        cp "$root/../note-160-layout/$name.lean" "$out/"
    fi
    # lake env can put the native Lean binary ahead of the elan proxy.
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
         -Dlinter.all=false -R "$out" -o "$out/$name.olean" "$out/$name.lean" >> "$out/run.log" 2>&1; then
        cat "$out/run.log"
        exit 1
    fi
done
cat "$out/run.log"
if grep -Eq 'sorryAx|uses .*sorry|error:' "$out/run.log"; then exit 1; fi
diff -u "$root/expected.log" "$out/run.log"
