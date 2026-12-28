"""Use the pinned formula, subformula and gate-fault declarations verbatim."""
from pathlib import Path
from subprocess import check_output
import sys

pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
shared = 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/'
note = 'notes/000169-frege-superquadratic-lower-bound/lean/Superquadratic/'
src = Path(sys.argv[1])

def emit(file, first, last):
    raw = check_output(['git', '-C', str(src), 'show', pin + ':' + file])
    if raw != (src/file).read_bytes():
        raise ValueError('Source checkout does not match the pin')
    print('\n'.join(raw.decode().splitlines()[first-1:last]))

print('import Std')
emit(shared + 'CNF.lean', 6, 24)
print('end ProofSystems')
emit(shared + 'Derivation.lean', 7, 15)
print('end ProofSystems')
emit(shared + 'Frege.lean', 8, 60)
emit(shared + 'Frege/Basic.lean', 37, 42)
emit(shared + 'FregeDepth.lean', 43, 49)
emit(shared + 'Frege.lean', 64, 90)
print('end ProofSystems.Frege')
print('notation "ℕ" => Nat')
emit(note + 'Definitions/Tseitin.lean', 8, 18)
emit(note + 'Definitions/Tseitin.lean', 48, 59)
emit(note + 'Tautologies/Tseitin.lean', 20, 27)
emit(note + 'Definitions/ExtendedFrege.lean', 10, 21)
print(Path(__file__).with_name('Copies.lean').read_text())
