#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned upstream checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
parts="$repo/notes/000171-random-cnf-bounded-depth-frege/lean/RandomFrege"
git -C "$repo" diff --quiet "$pin" -- notes/000171-random-cnf-bounded-depth-frege/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
# Assemble the two original files, moving imports ahead of both bodies.
grep '^import ' "$parts/Definitions.lean"
grep '^import ' "$parts/Statements.lean" | grep -v '^import RandomFrege.Definitions$'
for part in Definitions Statements; do
  sed '/^import /d' "$parts/$part.lean"
  echo
done
cat "$here/Rules.lean"
