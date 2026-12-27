"""Build a lightweight replay using the pinned source's actual inference constructors."""
import pathlib, subprocess, sys
root = pathlib.Path(sys.argv[1]).resolve()
pin='a9d52cd52f439085d5bcb306a8c318cd258878e9'
folder='notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/'
def source(filename):
    return subprocess.check_output(['git','-C',str(root),'show',f'{pin}:{folder}{filename}.lean'],text=True)
cp = source('CuttingPlanes').splitlines()
print('import Std')
print(source('CNF'))
print(source('Derivation').split('-/', 1)[1])
print('namespace ProofSystems.CuttingPlanes')
print('variable {V : Type} [DecidableEq V]')
print('\n'.join(cp[12:16]).replace('@[ext] ','').replace('ℤ','Int'))
print('''/-- The proof is uniform in the map from clauses to initial lines. -/
class ClauseMap (V : Type) where
  translate : Clause V → Inequality V
variable [ClauseMap V]
abbrev ofClause : Clause V → Inequality V := ClauseMap.translate''')
for l,r in [(25,37),(44,47),(52,52)]:
    print('\n'.join(cp[l-1:r]).replace('ℤ','Int'))
print(pathlib.Path(__file__).with_name('Local.lean').read_text())
