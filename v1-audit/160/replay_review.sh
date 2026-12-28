#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?pinned source checkout}" && pwd)
audit=$(CDPATH='' cd -- "${2:-$root/../..}" && pwd)
: "${LEAN_PATH:?use the upstream lake environment}"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet HEAD -- notes/000160-circuit-size-to-depth/lean notes/000017-index-of-encryption-and-complexity-notes/lean/shared
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
export LEAN_PATH="$temp:$LEAN_PATH"
check () {
    elan run leanprover/lean4:v4.34.1 lean -j1 -R "$temp" -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -Dlinter.all=false "$@"
}
if [ "${USE_CACHE:-0}" != 1 ]; then
    for m in SlotsMachine FreshPadding PairEnd TimedPad PaddedFormat DomainTrial DomainStage DomainBridge Thin OriginalShape Piece Combine Alternation PrintStrict StrictReduction StrictBound Scope UniversalFirst First Partial Sparse; do
        echo "Checking $m" >> "$temp/build.log"
        if [ -f "$audit/note-160-strict/$m.lean" ]; then
            cp "$audit/note-160-strict/$m.lean" "$temp/"
        else
            cp "$audit/note-160-layout/$m.lean" "$temp/"
        fi
        check -o "$temp/$m.olean" "$temp/$m.lean" >> "$temp/build.log" || { tail -30 "$temp/build.log"; exit 1; }
    done
    diff -u "$audit/note-160-strict/expected.log" "$temp/build.log"
fi
for part in Exact Dependencies; do
    cat "$audit/audit-dec27/strict160/PromiseUse.lean" "$root/$part.lean" > "$temp/Test.lean"
    if ! check -Dpp.fullNames=true "$temp/Test.lean" > "$temp/review.log" 2>&1; then
        cat "$temp/review.log"
        exit 1
    fi
    diff -u "$root/$part.log" "$temp/review.log"
    cat "$temp/review.log"
done
