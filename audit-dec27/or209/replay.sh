#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' Common.lean; then exit 1; fi
if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true Common.lean > "$out/check.log" 2>&1; then
    cat "$out/check.log"
    exit 1
fi
if grep -E 'sorryAx|error:|warning:' "$out/check.log"; then exit 1; fi
test "$(grep -c '^.Common209\.' "$out/check.log")" -eq 10
diff -u expected.log "$out/check.log"
python3 -B finite.py > "$out/finite.log"
diff -u finite.log "$out/finite.log"
cat "$out/check.log" "$out/finite.log"
