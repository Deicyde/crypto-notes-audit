#!/bin/sh
set -eu
repo=$(CDPATH='' cd -- "${1:?Path to pinned crypto-notes checkout}" && pwd)
cd "$(dirname "$0")"
: "${LEAN_PATH:?Use the pinned Mathlib build or Lake environment}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -I -B source.py "$repo"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern)([^[:alnum:]_]|$)' Witness.lean; then exit 1; fi
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true Witness.lean > "$out/actual.log" 2>&1; then
    cat "$out/actual.log"
    exit 1
fi
if grep -E 'sorryAx|uses .*sorry|warning:|error:' "$out/actual.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/actual.log")" -eq 15
diff -u expected.log "$out/actual.log"
python3 -I -B check.py > "$out/check.log"
diff -u check.log "$out/check.log"
cat "$out/actual.log" "$out/check.log"
