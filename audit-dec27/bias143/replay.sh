#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
source=$(CDPATH='' cd -- "${1:?Pass the pinned anthropics/crypto-notes checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$source" rev-parse HEAD)" = "$pin"
git -C "$source" diff --quiet "$pin" -- notes/000143-beyond-five-n-gates notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Bits.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B "$here/extract.py" "$source" "$tmp/Pinned.lean"
for m in Views Codes Estimates; do cp "$here/$m.lean" "$tmp/"; done
cd "$tmp"
export LEAN_PATH="$tmp"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
for m in Pinned Views Codes Estimates; do
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true -o "$m.olean" "$m.lean" >> report 2>&1; then
    cat report; exit 1
  fi
done
if grep -E 'sorryAx|warning:|error:' report; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' report)" -eq 21
diff -u "$here/expected.log" report
python3 -B "$here/check.py" > python-log
diff -u "$here/expected-python.log" python-log
cat report
