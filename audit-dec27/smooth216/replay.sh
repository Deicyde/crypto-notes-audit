#!/bin/sh
set -eu
cd "$(dirname "$0")"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern)([^[:alnum:]_]|$)' Smooth.lean; then exit 1; fi
if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true -Dpp.fullNames=true Smooth.lean > "$scratch/lean.log" 2>&1; then
  cat "$scratch/lean.log"
  exit 1
fi
if grep -E 'sorryAx|error:|warning:' "$scratch/lean.log"; then exit 1; fi
test "$(grep -c "^'Smooth216\." "$scratch/lean.log")" -eq 17
diff -u expected.log "$scratch/lean.log"
cat "$scratch/lean.log"
python3 -I -B check.py > "$scratch/check.log"
diff -u check.log "$scratch/check.log"
cat "$scratch/check.log"
