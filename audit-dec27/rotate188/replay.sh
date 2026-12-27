#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in Algebra.lean Bounds.lean Uniform.lean; do
    if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option)([^[:alnum:]_]|$)' "$f"; then exit 1; fi
    if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true "$f" >> "$tmp/lean.log" 2>&1; then
        cat "$tmp/lean.log"
        exit 1
    fi
done
if grep -E 'sorryAx|error:|warning:' "$tmp/lean.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$tmp/lean.log")" -eq 23
diff -u expected.log "$tmp/lean.log"
python3 -B check.py > "$tmp/check.log"
diff -u check.log "$tmp/check.log"
cat "$tmp/lean.log" "$tmp/check.log"
