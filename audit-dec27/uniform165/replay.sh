#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
prior="$here/../repair165"
repo=$(CDPATH='' cd -- "${1:?Pass the pinned crypto-notes checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions \
  notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime \
  notes/000165-ram-nondeterministic-linear-time/tex
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
sh "$prior/extract.sh" "$repo" "$out"
cmp "$prior/WordSource.lean" "$out/WordSource.lean"
cmp "$prior/MemorySource.lean" "$out/RamLinearTime/Definitions/InMemory.lean"
ram="$repo/notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime"
{
  echo 'import WordSource'
  echo 'namespace RamLinearTime'
  echo 'open Complexity.WordRAM'
  echo 'noncomputable section'
  sed -n '38,40p' "$ram/Definitions.lean"
  sed -n '77,81p' "$ram/Programming/Subroutines.lean"
  echo 'end'
  echo 'end RamLinearTime'
} > "$out/Calls.lean"
export LEAN_PATH="$out"
cd "$out"
for mod in Words Interface; do cp "$prior/$mod.lean" .; done
audit="Bounds Layout Transfer"
for mod in $audit; do cp "$here/$mod.lean" .; done
for mod in Shared/Complexity/Definitions/WordRAM RamLinearTime/Definitions/InMemory WordSource Calls Words Interface $audit; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$mod.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true -DwarningAsError=true -o "$mod.olean" "$mod.lean" >> run.log 2>&1; then
    cat run.log
    exit 1
  fi
done
if grep -E 'sorryAx|warning:|error:' run.log; then exit 1; fi
cat run.log
test "$(grep -c 'depends on axioms:' run.log)" -eq 31
diff -u "$here/expected.log" run.log
python3 -I -B "$here/check.py" > check.log
diff -u "$here/check.log" check.log
