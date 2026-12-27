#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned upstream checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000165-ram-nondeterministic-linear-time/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run under lake env or set LEAN_PATH to the compiled pinned modules}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for name in Clock165 Window Collision Delay Counter Compare MemoryCounter AllWidths; do
  case "$name" in
    Counter|Compare|MemoryCounter) cp "$here/../ripple165/$name.lean" "$out/" ;;
    *) cp "$here/$name.lean" "$out/" ;;
  esac
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$out/$name.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dlinter.all=false -Dpp.fullNames=true -R "$out" -o "$out/$name.olean" \
    "$out/$name.lean" >> "$out/run.log" 2>&1; then cat "$out/run.log"; exit 1; fi
done
if grep -E 'sorryAx|error:|warning:' "$out/run.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")" -eq 42
diff -u "$here/all.log" "$out/run.log"
cat "$out/run.log"
