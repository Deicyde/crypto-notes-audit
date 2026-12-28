#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH PYTHONOPTIMIZE
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for name in Fallback Budget; do
  cp "$name.lean" "$out/"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|implemented_by|set_option)([^[:alnum:]_]|$)' "$out/$name.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DwarningAsError=true -Dpp.fullNames=true -R "$out" -o "$out/$name.olean" "$out/$name.lean" >>"$out/lean.log" 2>&1; then
    cat "$out/lean.log"; exit 1
  fi
done
if grep -E 'sorryAx|error:|warning:' "$out/lean.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/lean.log")" -eq 12
diff -u expected.log "$out/lean.log"
python3 -I -B check.py > "$out/check.log"
diff -u check.log "$out/check.log"
cat "$out/lean.log" "$out/check.log"
