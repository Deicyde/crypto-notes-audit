#!/bin/sh
set -eu
cd "$(dirname "$0")"
source_dir=${1:?Pass a checkout of anthropics/crypto-notes at a9d52cd}
audit=${2:-../..}
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
python3 -I -B pump.py "$source_dir" >"$temp/finite"
diff -u finite-pump.log "$temp/finite"
python3 -I -B check.py >"$temp/check"
diff -u check.log "$temp/check"
for m in Pump Mark Cycle Layout Projection Append Triple; do
  cp "$m.lean" "$temp/"
done
for m in Split Runs; do
  cp "$audit/note-192/$m.lean" "$temp/"
done
(
  cd "$temp"
  export LEAN_PATH="$PWD"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|run_tac|partial)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
  for m in Pump Mark Cycle Layout Projection Append Triple Split Runs; do
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true \
      -o "$m.olean" "$m.lean" >"$m.out" 2>&1; then
      cat "$m.out" >&2
      exit 1
    fi
    cat "$m.out" >> lean.out
  done
  if grep -E 'sorryAx|error:|warning:' lean.out; then exit 1; fi
  test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' lean.out)" -eq 78
)
diff -u expected.log "$temp/lean.out"
diff -u pump.log "$temp/Pump.out"
cat "$temp/Pump.out" "$temp/finite" > "$temp/negative"
diff -u pump-verified.log "$temp/negative"
cat "$temp/lean.out" "$temp/finite" "$temp/check"
