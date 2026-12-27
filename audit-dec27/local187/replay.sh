#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the upstream checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
src=notes/000017-index-of-encryption-and-complexity-notes/lean/shared
mod=Shared/Complexity/Definitions/WordRAM
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/Shared/Complexity/Definitions"
git -C "$repo" show "$pin:$src/$mod.lean" > "$out/$mod.lean"
cp "$here/Table.lean" "$out/"
cd "$out"
export LEAN_PATH="$out"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by)([^[:alnum:]_]|$)' Table.lean "$mod.lean"; then exit 1; fi
for file in "$mod" Table; do
  if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
   -Dpp.fullNames=true -o "$file.olean" "$file.lean" >>run.log 2>&1; then cat run.log; exit 1; fi
done
if grep -E 'sorryAx|error:|warning:' run.log; then exit 1; fi
test "$(grep -c 'depends on axioms:' run.log)" -eq 8
diff -u "$here/expected.log" run.log
cat run.log
