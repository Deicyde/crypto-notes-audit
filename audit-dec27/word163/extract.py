"""Build a small test module from the pinned, unmodified upstream declarations."""
from pathlib import Path
from subprocess import check_output
import sys

pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
shared = 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/'
defs = 'notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/'

def emit(path, start=1, end=None):
    data = check_output(['git', '-C', sys.argv[1], 'show', pin + ':' + path + '.lean'])
    print('\n'.join(data.decode().splitlines()[start - 1:end]))

print('''import Std
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Support
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bits
''')
emit(shared + 'ProofSystems/CNF')
print('namespace Shared')
emit(shared + 'LinearAlgebra/Definitions/Growth', 15, 16)
print('end Shared')
emit(defs + 'RAM', 5, 8)
emit(defs + 'RAM', 27, 105)
emit(defs + 'Classes', 10, 24)
print('open ProofSystems (CNF)')
emit(defs + 'Formulas', 62, 63)
emit(defs + 'Formulas', 85, 99)
print((Path(__file__).resolve().parent / 'Normalize.lean').read_text().split('import SatTimeSpace.Definitions.Formulas\n', 1)[1])
