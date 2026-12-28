"""Assemble pinned note 173 definitions, renaming lemmas and audit proofs."""
from pathlib import Path
from subprocess import check_output
import sys
pin='a9d52cd52f439085d5bcb306a8c318cd258878e9'
p='notes/000173-frege-depth-hierarchy/lean/DepthHierarchy/'
previous=''
for name in ('Definitions/SequentCalculus','Formulas/ThreeCNF','Formulas/Ordering','Formulas/Lift'):
    s=check_output(['git','-C',sys.argv[1],'show',pin+':'+p+name+'.lean']).decode()
    if previous:
        head='import DepthHierarchy.'+previous.replace('/','.')+'\n'
        assert s.startswith(head)
        s=s[len(head):]
    else:
        assert s.startswith('import Mathlib\n')
        s='import Mathlib.Data.Fin.VecNotation\nimport Mathlib.Data.Fintype.EquivFin\nimport Mathlib.Basic.Finite.Sigma\nimport Mathlib.Basic.Finite.Sum\nimport Mathlib.Tactic.FinCases\nimport Mathlib.Tactic.ProxyType\nimport Mathlib.Tactic.Positivity\nimport Shared.ProofSystems.Derivation.Basic\n'+s.split('\n',1)[1]
    print(s)
    previous=name
def lines(name,i,j):
    data=check_output(['git','-C',sys.argv[1],'show',pin+':'+p+name+'.lean']).decode().splitlines()
    print('\n'.join(data[i-1:j]))
lines('Sequents',7,26)
print('end Formula\nend DepthHierarchy.LK')
lines('UpperBound/Expansion',9,10)
lines('UpperBound/Expansion',84,121)
print('end DepthHierarchy.Upper')
print('namespace DepthHierarchy\nopen ProofSystems LK')
lines('LowerBound/Defender',13,32)
lines('Main',20,27)
print('end DepthHierarchy')
print(Path(__file__).with_name('Transfers.lean').read_text(),end='')
