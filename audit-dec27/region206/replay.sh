#!/bin/sh
set -eu
cd "$(dirname "$0")"
source=$(CDPATH='' cd -- "${1:?Path to pinned source checkout}" && pwd)
: "${LEAN_PATH:?Provide the pinned RealLDC.Codes.Decoders build via lake env}"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$source" rev-parse HEAD)" = "$pin"
git -C "$source" diff --quiet "$pin" -- notes/000206-real-ldc-superpolynomial-length/lean \
  notes/000206-real-ldc-superpolynomial-length/tex notes/000017-index-of-encryption-and-complexity-notes/lean/shared
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
cp Region.lean Transfer.lean "$temp/"
(
  cd "$temp"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for m in Region Transfer; do
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true \
      -o "$m.olean" "$m.lean" >"$m.out" 2>&1; then
      cat "$m.out" >&2
      exit 1
    fi
    cat "$m.out" >> lean.out
  done
  if grep -E 'sorryAx|error:|warning:' lean.out; then exit 1; fi
  test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' lean.out)" -eq 12
)
diff -u expected.log "$temp/lean.out"
cat "$temp/lean.out"
