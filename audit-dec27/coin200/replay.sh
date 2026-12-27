#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
source_root=$(cd "${1:?supply a path to the source checkout}" && pwd)
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B extract.py "$source_root" >"$d/Combined.lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option)([^[:alnum:]_]|$)' "$d/Combined.lean"; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -R "$d" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dpp.fullNames=true "$d/Combined.lean" >"$d/actual.log" 2>&1; then cat "$d/actual.log"; exit 1; fi
if grep -E 'sorryAx|error:|warning:' "$d/actual.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$d/actual.log")" -eq 24
diff -u expected.log "$d/actual.log"
python3 -B check.py > "$d/check.log"
diff -u check.log "$d/check.log"
cat "$d/actual.log" "$d/check.log"
