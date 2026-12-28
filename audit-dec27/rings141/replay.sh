#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${1:?Pass the pinned upstream checkout}" && pwd)
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
source_dir="$repo/notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP"
git -C "$repo" diff --quiet "$pin" -- notes/000141-simple-tractable-csp-algorithm/lean \
  notes/000017-index-of-encryption-and-complexity-notes/lean/shared
: "${LEAN_PATH:?Run under lake env or set LEAN_PATH to the compiled pinned modules}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
sed -n '92,103p' "$source_dir/Examples.lean" > "$out/original"
sed -n '/^-- Begin CC0 excerpt/,/^-- End excerpt/p' "$here/Condition.lean" | sed '1d;$d' > "$out/excerpt"
cmp "$out/original" "$out/excerpt"
for mod in Projection Condition Native Family; do
  cp "$here/$mod.lean" "$out"
  case "$mod" in
    Projection) imports='import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas' ;;
    Family) imports='import Native
import Projection
import TractableCSP.Statements' ;;
    Condition) imports='import TractableCSP.Algorithm
import TractableCSP.LichterPago.Statements
import TractableCSP.LichterPago.LocalDistributions' ;;
    Native) imports='import TractableCSP.LichterPago.Tseitin
import Condition' ;;
  esac
  test "$(grep '^import ' "$out/$mod.lean")" = "$imports"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|partial)([^[:alnum:]_]|$)' "$out/$mod.lean"; then exit 1; fi
  if ! elan run leanprover/lean4:v4.34.1 lean -j1 -DwarningAsError=true \
      -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.fullNames=true \
      -R "$out" -o "$out/$mod.olean" "$out/$mod.lean" >> "$out/run.log" 2>&1; then
    cat "$out/run.log"
    exit 1
  fi
done
if grep -E 'sorryAx|error:|warning:' "$out/run.log"; then cat "$out/run.log"; exit 1; fi
test "$(grep -Ec '^.TractableCSP.Audit141\..*(depends on axioms:|does not depend on any axioms)' "$out/run.log")" -eq 16
diff -u "$here/expected.log" "$out/run.log"
cat "$out/run.log"
