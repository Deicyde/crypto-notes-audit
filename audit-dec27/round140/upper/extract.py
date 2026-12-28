"""Use only theorem 9.1(c), the finite product definitions and maximal monomials."""
from pathlib import Path
import sys

notes = Path(sys.argv[1]) / 'notes'
common = notes / '000017-index-of-encryption-and-complexity-notes/lean/shared/Shared'
note = notes / '000140-aaronson-ambainis-proof/lean/AaronsonAmbainis'

def take(module, *slices, folder=note):
    lines = (folder / (module+'.lean')).read_text().splitlines()
    for a,b in slices:
        print('\n'.join(lines[a-1:b]), end='\n\n')

print("""import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Module.NatInt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Finset.Update
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Logic.Function.DependsOn
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Choose

noncomputable section""")
take('Probability/Definitions', (17,23), folder=common)
take('Quantum/Definitions/Degree', (8,20), folder=common)
take('Definitions/ProductSpaces', (13,36), (47,54), (94,123), (128,128))
print('end AaronsonAmbainis')
take('Statements/DisjointSupports', (12,12), (25,38), (55,60))
print('end AaronsonAmbainis')
take('Basics/Subcubes', (12,18))
print('end AaronsonAmbainis')
take('DisjointSupports/Monomials', (11,109))
take('DisjointSupports/RunningTotals', (17,24))
print('end AaronsonAmbainis')
take('Basics/Trees', (6,10), (21,23))
print('end AaronsonAmbainis.QueryTree\nend')
for name in sys.argv[2:]:
    contents = Path(name + '.lean').read_text()
    assert contents.startswith('import AaronsonAmbainis.DisjointSupports\n')
    print(contents.split('\n',1)[1])
