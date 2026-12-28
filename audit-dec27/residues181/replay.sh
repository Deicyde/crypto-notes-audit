#!/bin/sh
set -eu
source=$(cd "${1:?Pass the upstream checkout}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
note=notes/000181-shift-conjugacy-decidable
test "$(git -C "$source" rev-parse HEAD)" = "$pin"
git -C "$source" diff --quiet "$pin" -- "$note/lean" "$note/code/obstruction.py" "$note/tex"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset LEAN_PATH
python3 -B - "$source/$note/lean/ShiftConjugacy/NamedClass.lean" <<'PY'
from pathlib import Path
import sys
line, = [s.strip() for s in Path(sys.argv[1]).read_text().splitlines() if 'let negate (r :' in s]
expected = line.replace('let negate', 'def negate').replace('ℕ','Nat')
if expected not in Path("Lift.lean").read_text().splitlines():
    raise SystemExit("Postprocessing differs from the pinned source")
PY
for file in Pairs.lean Independent.lean Lift.lean; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by)([^[:alnum:]_]|$)' "$file"; then exit 1; fi
  if ! lean +leanprover/lean4:v4.34.1 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.fullNames=true "$file" >>"$tmp/run.log" 2>&1; then cat "$tmp/run.log"; exit 1; fi
done
if grep -E 'sorryAx|error:|warning:' "$tmp/run.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$tmp/run.log")" -eq 20
diff -u expected.log "$tmp/run.log"
python3 -B check.py "$source" >"$tmp/check.log"
diff -u check.log "$tmp/check.log"
cat "$tmp/run.log" "$tmp/check.log"
