#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'for f in "$out"/*; do if test -f "$f"; then unlink "$f"; fi; done; rmdir "$out"' EXIT
export LEAN_PATH="$out"
unset PYTHONOPTIMIZE
for name in Count Schedules Scope; do
  file="$name.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|implemented_by|extern)([^[:alnum:]_]|$)' "$file"; then exit 1; fi
  if ! lean +leanprover/lean4:v4.34.1 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true -o "$out/$name.olean" "$file" >> "$out/lean.log" 2>&1; then
    cat "$out/lean.log"
    exit 1
  fi
done
if grep -E 'sorryAx|error:|warning:' "$out/lean.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/lean.log")" -eq 18
python3 -B example.py > "$out/example.log"
diff -u expected.log "$out/lean.log"
diff -u example.log "$out/example.log"
cat "$out/lean.log" "$out/example.log"
