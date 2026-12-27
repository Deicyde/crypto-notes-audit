#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the path of the pinned crypto-notes checkout}" && pwd)
layout="$here/../../note-160-layout"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000160-circuit-size-to-depth/lean notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Use lake env or set LEAN_PATH to the compiled pinned dependencies}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
compile() {
    if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$out/$1.lean"; then exit 1; fi
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -Dlinter.all=false -Dpp.fullNames="$2" -R "$out" -o "$out/$1.olean" "$out/$1.lean" >>"$3" 2>&1; then
        cat "$3"
        exit 1
    fi
    if grep -E 'sorryAx|error:|warning:' "$3"; then exit 1; fi
}
inputs160="SlotsMachine FreshPadding PairEnd TimedPad PaddedFormat DomainTrial DomainStage DomainBridge Thin"
# Read only the recorded sections belonging to the imported proof chain.
awk -v list="$inputs160" '/^Checking / { show = index(" " list " ", " " $2 " ") > 0 } show' \
    "$layout/expected.log" >"$out/base.expected"
for name in $inputs160; do
    cp "$layout/$name.lean" "$out/"
    echo "Checking $name" >>"$out/base.log"
    compile "$name" false "$out/base.log"
done
diff -u "$out/base.expected" "$out/base.log"
cp "$here/Simultaneous.lean" "$out/"
compile Simultaneous true "$out/result.log"
test "$(grep -c 'depends on axioms:' "$out/result.log")" -eq 2
diff -u "$here/expected.log" "$out/result.log"
cat "$out/result.log"
