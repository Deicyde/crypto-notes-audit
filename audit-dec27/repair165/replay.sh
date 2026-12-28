#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned crypto-notes checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions \
  notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime \
  notes/000165-ram-nondeterministic-linear-time/tex
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
sh "$here/extract.sh" "$repo" "$out"
cmp "$here/WordSource.lean" "$out/WordSource.lean"
cmp "$here/MemorySource.lean" "$out/RamLinearTime/Definitions/InMemory.lean"
export LEAN_PATH="$out"
cd "$out"
audit="Words Interface Start Costs InPlace Separate MemoryPrefix LibraryPrefix MemoryResult LibraryResult Repair Readback Witness"
for mod in $audit; do cp "$here/$mod.lean" .; done
for mod in Shared/Complexity/Definitions/WordRAM RamLinearTime/Definitions/InMemory WordSource $audit; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$mod.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DwarningAsError=true \
      -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$mod.olean" "$mod.lean" >> run.log 2>&1; then
    cat run.log
    exit 1
  fi
done
if grep -E 'sorryAx|warning:|error:' run.log; then exit 1; fi
test "$(grep -c 'depends on axioms:' run.log)" -eq 50
diff -u "$here/expected.log" run.log
cat run.log
