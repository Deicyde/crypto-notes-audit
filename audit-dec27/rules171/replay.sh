#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned upstream checkout}" && pwd)
: "${LEAN_PATH:?Run under lake env with the pinned Shared modules available}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
sh "$here/prepare.sh" "$repo" > "$out/Combined.lean"
cp "$here/Narrow.lean" "$out/"
check() {
  file=$1
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$out/$file.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true -R "$out" "$out/$file.lean" > "$out/$file.log" 2>&1; then cat "$out/$file.log"; exit 1; fi
  if grep -E 'sorryAx|error:|warning:' "$out/$file.log"; then exit 1; fi
  test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/$file.log")" -eq "$2"
  diff -u "$here/$3" "$out/$file.log"
  cat "$out/$file.log"
}
check Combined 9 expected.log
check Narrow 11 Narrow.log
