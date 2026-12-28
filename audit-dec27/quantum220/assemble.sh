#!/bin/sh
set -eu
src=$(cd "${1:?path to crypto-notes checkout}" && pwd)
cd "$(dirname "$0")"
pin=a9d52cd52f439085d5bcb306a8c318cd258878e9
q=notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Quantum/Definitions
n=notes/000220-quantum-entropy-new-inequality/lean/QuantumEntropy
part() {
  git -C "$src" show "$pin:$1.lean" | sed -n "$2"
}
cat <<'LEAN'
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/- Definitions from the pinned CC0 source. Only selected declarations,
their namespace context and the statements under review are included. -/
noncomputable section
namespace Shared.Quantum
open Matrix
open scoped ComplexOrder
section
variable {ι κ α : Type}
LEAN
part "$q/States" '51p'
part "$q/Mixed" '13,20p;24,27p'
echo end
part "$q/Information" '11p;19,20p'
echo 'end Shared.Quantum'
echo 'end'
part "$n/Definitions" '10,99p'
echo 'end QuantumEntropy'
echo 'end'
part "$n/Statements" '10,24p;31,32p'
echo 'end QuantumEntropy'
cat Coordinates.lean
