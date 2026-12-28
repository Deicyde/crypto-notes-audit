#!/bin/sh
# Verbatim CC0 sections from the pinned files, with smaller imports.
set -eu
repo=${1:?Pass the pinned source checkout}
shared="$repo/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions"
equations="$repo/notes/000184-pcp-by-determinants/lean/DeterminantPCP/Arithmetization/Equations.lean"
cat <<'LEAN'
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
noncomputable section
namespace Complexity
LEAN
grep '^abbrev F2 ' "$shared/Bits.lean"
sed -n '15,31p;37,43p' "$shared/Netlist.lean"
grep '^def CircuitSAT ' "$shared/Satisfiability.lean"
echo 'end Complexity'
echo 'namespace Ordering184'
echo 'open Complexity'
sed -n '27,31p;35,39p' "$equations"
echo 'end Ordering184'
