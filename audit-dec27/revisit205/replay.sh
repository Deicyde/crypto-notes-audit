#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$(CDPATH='' cd -- "${1:?Pass the pinned upstream checkout}" && pwd)
: "${LEAN_PATH:?Use lake env with the six shared dependencies built}"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
python3 -I -B extract.py "$src" > "$temp/Check.lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' "$temp/Check.lean"; then exit 1; fi
if ! (cd "$temp" && elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false \
  -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true \
  -o Check.olean Check.lean) > "$temp/lean.out" 2>&1; then
  cat "$temp/lean.out" >&2
  exit 1
fi
if grep -E 'sorryAx|warning:|error:' "$temp/lean.out"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$temp/lean.out")" -eq 22
diff -u expected.log "$temp/lean.out"
python3 -I -B check.py > "$temp/check.out"
diff -u check.log "$temp/check.out"
cat "$temp/lean.out"
