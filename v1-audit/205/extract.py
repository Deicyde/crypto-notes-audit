"""Extract the pinned HasChecks predicate and add the independent check."""
import sys
from pathlib import Path
from subprocess import check_output

src = Path(sys.argv[1])
sha = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
file = 'notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/Constructions/Checks.lean'
raw = check_output(['git', '-C', str(src), 'show', sha+':'+file])
if (src/file).read_bytes() != raw:
    raise RuntimeError("Modified source")
s = raw.decode()
print('''import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
open Function
open Fintype (card)
namespace Check205
variable {ι A : Type}
''')
print(s[s.index('def HasChecks '):s.index('/-- A code may')])
print(Path(__file__).with_name('Schedule.lean').read_text())
