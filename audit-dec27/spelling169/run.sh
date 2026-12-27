#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
unset LEAN_PATH PYTHONOPTIMIZE
python3 -B replay.py "${1:?Pass the upstream checkout}" > "$out/check.lean"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|unsafe|native_decide|sorryAx|extern|implemented_by)([^[:alnum:]_]|$)' "$out/check.lean"; then exit 1; fi
if grep -En 'set_option|(^|[^[:alnum:]_])axiom([^[:alnum:]_]|$)' Spine.lean; then exit 1; fi
if ! lean +leanprover/lean4:v4.34.1 -j1 --stdin < "$out/check.lean" > "$out/run.log" 2>&1; then cat "$out/run.log"; exit 1; fi
if grep -E 'sorryAx|error:|warning:' "$out/run.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/run.log")" -eq 13
diff -u Spine.log "$out/run.log"
cat "$out/run.log"
