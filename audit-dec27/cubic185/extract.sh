#!/bin/sh
set -eu
common=$1/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Algebra/Graphs
cubic=$1/notes/000185-minimum-bisection-no-ptas/lean/MinimumBisection/Graphs/Cubic.lean
cat <<'LEAN'
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
LEAN
sed -n '7,14p' "$common/Defs.lean"
sed -n '43,45p;51,59p;113p' "$common/Basic.lean"
sed -n '17,19p;23,43p;57,69p;101,196p' "$cubic"
cat <<'LEAN'
#print axioms regular
#print axioms cutSize_whole
#print axioms sum_neighbors
#print axioms sum_leaves_link
end IsLongCycle
end MinimumBisection.Cubic
end
LEAN
