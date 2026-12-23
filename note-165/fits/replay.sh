#!/bin/sh
# Invoke in the environment of a built, pinned note 165 checkout.
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the path of the pinned crypto-notes checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet HEAD -- notes/000165-ram-nondeterministic-linear-time/lean notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Use lake env, or set LEAN_PATH to the pinned dependency build}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp "$root/assemble.py" "$root"/*.lean.in "$root/ThirdCell.lean" "$root/FirstCell.lean" "$out/"
python3 -B "$out/assemble.py" "$repo"
for module in FitsLibrary FitsMemory; do
    cmp "$root/$module.lean" "$out/$module.lean"
done
cp "$root/FitsBridge.lean" "$root/FitsMemoryBridge.lean" "$out/"
export LEAN_PATH="$out:$LEAN_PATH"
for module in ThirdCell FirstCell FitsLibrary FitsMemory FitsBridge FitsMemoryBridge; do
    echo "Checking $module"
    if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false \
        -R "$out" -o "$out/$module.olean" "$out/$module.lean" > "$out/$module.log" 2>&1; then
        cat "$out/$module.log"
        exit 1
    fi
    cat "$out/$module.log"
    if grep -Eq 'sorryAx|uses .*sorry|error:' "$out/$module.log"; then exit 1; fi
    grep -Eq 'depends on axioms:|does not depend on any axioms' "$out/$module.log"
done
