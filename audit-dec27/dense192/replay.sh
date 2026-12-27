#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
sh "$here/extract.sh" "$1" > "$build/Source.lean"
cmp "$here/Source.lean" "$build/Source.lean"
cp "$here/Dense.lean" "$build/"
cd "$build"
export LEAN_PATH="$build"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Source.lean Dense.lean; then
  exit 1
fi
for f in Source Dense; do
  lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -o "$f.olean" "$f.lean" > "$f.log" || { cat "$f.log"; exit 1; }
done
test ! -s Source.log
test "$(grep -c 'depends on axioms:' Dense.log)" -eq 8
if grep -E 'sorryAx|warning:|error:' Dense.log; then exit 1; fi
diff -u "$here/expected.log" Dense.log
cat Dense.log
