#!/bin/sh
set -eu
cd "$(dirname "$0")"
repo=$(CDPATH='' cd -- "${1:?Pass the pinned source repository}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet "$pin" -- notes/000141-simple-tractable-csp-algorithm/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Use the pinned build of TractableCSP.Algorithm}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial|run_tac)([^[:alnum:]_]|$)' Local.lean Cuts.lean Signs.lean Flow.lean; then exit 1; fi
test "$(grep '^import ' Local.lean)" = 'import TractableCSP.Algorithm'
test "$(grep '^import ' Cuts.lean)" = 'import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases'
test "$(grep '^import ' Signs.lean)" = 'import Local
import Cuts'
test "$(grep '^import ' Flow.lean)" = 'import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation'
# The first three modules use the same namespace. The native import includes Mathlib.
{
  cat Local.lean
  sed '/^import /d' Cuts.lean
  sed '/^import /d' Signs.lean
} > "$out/Boundary.lean"
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DwarningAsError=true \
    -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true \
    -DmaxHeartbeats=2500000 --tstack=65536 -o "$out/Boundary.olean" "$out/Boundary.lean" \
    >"$out/lean.log" 2>&1; then
  cat "$out/lean.log" >&2
  exit 1
fi
cp Flow.lean "$out/"
if ! elan run leanprover/lean4:v4.34.1 lean -j1 -R "$out" -DwarningAsError=true \
    -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true \
    -DmaxHeartbeats=2500000 --tstack=65536 -o "$out/Flow.olean" "$out/Flow.lean" \
    >>"$out/lean.log" 2>&1; then
  cat "$out/lean.log" >&2
  exit 1
fi
if grep -E 'sorryAx|warning:|error:' "$out/lean.log"; then exit 1; fi
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/lean.log")" -eq 25
diff -u expected.log "$out/lean.log"
python3 -I -B check.py > "$out/python.log"
diff -u expected-python.log "$out/python.log"
cat "$out/lean.log"
