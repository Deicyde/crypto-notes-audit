#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
src=$(CDPATH='' cd -- "${1:?Pass the pinned checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
git -C "$src" diff --quiet "$pin" -- notes/000178-graph-isomorphism-n-log-n/lean \
 notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run from lake env with GraphIsomorphism.Degree.Layers built}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for file in LayerTest Small Exact ReachTest;do
  cp "$here/$file.lean" "$out/"
  if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$out/$file.lean"; then exit 1;fi
  case "$file" in
    LayerTest|ReachTest) imports='import GraphIsomorphism.Degree.Layers';;
    Small) imports='import GraphIsomorphism.Groups.Gamma';;
    Exact) imports='import LayerTest
import Small';;
  esac
  test "$(grep '^import ' "$out/$file.lean")" = "$imports"
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DautoImplicit=false \
    -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true \
    -o "$out/$file.olean" "$out/$file.lean" >> "$out/run.log" 2>&1;then cat "$out/run.log";exit 1;fi
done
if grep -E 'sorryAx|error:|warning:' "$out/run.log";then exit 1;fi
test "$(grep -Ec '^.GraphIsomorphism\.Degree\.Audit\..*(depends on axioms:|does not depend on any axioms)' "$out/run.log")" -eq 21
diff -u "$here/expected.log" "$out/run.log"
cat "$out/run.log"
