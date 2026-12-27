#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for file in Residual.lean Orientation.lean; do
    if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx)([^[:alnum:]_]|$)' "$file"; then exit 1; fi
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true "$file" >> "$out/check.log" 2>&1; then
        cat "$out/check.log"
        exit 1
    fi
done
if grep -E 'sorryAx|error:|warning:' "$out/check.log"; then exit 1; fi
test "$(grep -c 'depends on axioms:' "$out/check.log")" -eq 10
diff -u expected.log "$out/check.log"
python3 -B limits.py > "$out/finite.log"
diff -u limits.log "$out/finite.log"
cat "$out/check.log" "$out/finite.log"
