#!/bin/sh
set -eu
cd "$(dirname "$0")"
source=$(CDPATH='' cd -- "${1:?Path to pinned source checkout}" && pwd)
: "${LEAN_PATH:?Provide the pinned List123.Refined build via lake env}"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$source" rev-parse HEAD)" = "$pin"
git -C "$source" diff --quiet "$pin" -- notes/000214-list-1-2-3-conjecture/lean \
  notes/000214-list-1-2-3-conjecture/tex notes/000017-index-of-encryption-and-complexity-notes/lean/shared
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
cp Support.lean Block.lean "$temp/"
(
  cd "$temp"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
  for m in Support Block; do
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true \
      "$m.lean" >"$m.out" 2>&1; then
      cat "$m.out" >&2
      exit 1
    fi
    cat "$m.out" >> lean.out
  done
  if grep -E 'sorryAx|error:|warning:' lean.out; then exit 1; fi
  test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' lean.out)" -eq 21
)
diff -u expected.log "$temp/lean.out"
python3 -I -B check.py >"$temp/check"
diff -u check.log "$temp/check"
cat "$temp/lean.out" "$temp/check"
