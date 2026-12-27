#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
audit=$(cd "$here/../.." && pwd)
base="$audit/theorem-impact/162"
root=$(cd "${1:?Pass the pinned upstream Git checkout}" && pwd)
note="$root/notes/000162-ram-time-in-less-space/lean/RamSpace"
shared="$root/notes/000017-index-of-encryption-and-complexity-notes/lean/shared"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$root" rev-parse HEAD)" = "$pin"
git -C "$root" diff --quiet "$pin" -- "$note/Definitions.lean" \
  "$note/AnyOperations/Statement.lean" "$shared/Shared/Complexity/Definitions/TuringMachine.lean" \
  "$shared/Shared/Complexity/Definitions/WordRAM.lean"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
mkdir -p Shared/Complexity/Definitions
export LEAN_PATH="$build"
runlean() {
  lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false "$@"
}
for item in WordRAM TuringMachine; do
  rel="Shared/Complexity/Definitions/$item"
  runlean -R "$shared" -o "$rel.olean" "$shared/$rel.lean"
done
cp "$audit/follow-up/RamChecks.lean" .
{
  cat "$base/Prefix.lean.in"
  printf '\n'
  sed -n '14,21p;26,28p;39,42p;120,138p' "$note/Definitions.lean"
  printf '\nnamespace RamSpace.AnyOperations\nopen Complexity\n'
  sed -n '14,87p' "$note/AnyOperations/Statement.lean"
  printf '\nend RamSpace.AnyOperations\n'
  cat "$base/Proof.lean.in"
} > WidthSeparation.lean
cmp WidthSeparation.lean "$base/WidthSeparation.lean"
cp "$here/Start.lean" "$here/Reader.lean" "$here/Saturation.lean" .
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' ./*.lean; then
  exit 1
fi
for item in RamChecks WidthSeparation Start Reader Saturation; do
  runlean -o "$item.olean" "$item.lean" > "$item.log" || { cat "$item.log"; exit 1; }
done
cat RamChecks.log WidthSeparation.log > base.log
diff -u "$base/check.log" base.log
cat Start.log Reader.log Saturation.log > all.log
test "$(grep -c "depends on axioms:" all.log)" -eq 24
if grep -E 'sorryAx|warning:|error:' all.log; then exit 1; fi
diff -u "$here/expected.log" all.log
cat all.log
