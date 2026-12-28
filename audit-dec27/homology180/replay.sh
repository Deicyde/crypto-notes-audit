#!/bin/sh
set -eu
cd "$(dirname "$0")"
repo=$(CDPATH='' cd -- "${1:?Path to pinned crypto-notes}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000180-mapping-class-conjugacy-gi-equivalent
: "${LEAN_PATH:?Use the pinned Lean and mathlib search path}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
python3 -I -B bundle.py "$repo" >"$out/Source180.lean"
for m in Walsh Minimum Balance Stars Grid Recover Lift Cosets Test Seven; do
  cp "$m.lean" "$out/"
done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern|set_option|run_tac|partial)([^[:alnum:]_]|$)' "$out"/*.lean; then exit 1; fi
(
  cd "$out"
  for m in Walsh Minimum Balance Stars Source180 Grid Recover Lift Cosets Test Seven; do
    if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R . -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.fullNames=true \
      -o "$m.olean" "$m.lean" >"$m.out" 2>&1; then
      cat "$m.out" >&2
      exit 1
    fi
    cat "$m.out" >> lean.log
  done
  if grep -E 'sorryAx|warning:|error:' lean.log; then exit 1; fi
  test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' lean.log)" -eq 73
)
diff -u expected.log "$out/lean.log"
for m in check matrix unordered; do
  python3 -I -B "$m.py" >"$out/$m.log"
  diff -u "$m.log" "$out/$m.log"
done
cat "$out/lean.log" "$out/check.log" "$out/matrix.log" "$out/unordered.log"
