"""Extract the unmodified declarations used in the precision check."""
from pathlib import Path
from subprocess import check_output
from sys import argv

pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
shared = 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/'
base = 'notes/000149-inner-product-not-in-ac0-parity/lean/AC0OfParities/'
switch = base + 'Matching/Switch'

def emit(path, start, end):
    raw = check_output(['git', '-C', argv[1], 'show', pin+':'+path+'.lean'])
    print('\n'.join(raw.decode().splitlines()[start-1:end]), end='\n\n')

print('''import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Module.Lattice
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
noncomputable section
''')
emit(shared+'Probability/Definitions',17,45)
print('end Law')
emit(shared+'Probability/Fourier/Definitions',13,23)
print('section')
emit(shared+'Algebra/MvPolynomial/Defs',10,17)
print('end')
print('namespace AC0OfParities\nsection\nvariable {Ω : Type}')
emit(base+'Definitions',97,111)
print('end\nsection')
emit(base+'Coefficients',16,22)
emit(base+'Coefficients',26,28)
emit(base+'Coefficients',34,35)
emit(base+'Mask',23,27)
print((Path(__file__).resolve().parent/'Sign.lean.in').read_text())
print('end')
emit(switch,16,29)
emit(switch,34,35)
emit(switch,46,47)
print('''theorem J_mul_J (f : Ω → ZMod 2) : J f * J f = 1 := by
  rw [J, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext z
  change bitSign (f z) * bitSign (f z) = 1
  unfold bitSign
  split <;> norm_num''')
emit(switch,51,112)
print('end Switch')
print((Path(__file__).resolve().parent/'Precision.lean.in').read_text())
