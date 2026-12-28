from subprocess import check_output
from sys import argv
from pathlib import Path
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
base = 'notes/000141-simple-tractable-csp-algorithm/lean/TractableCSP/'
def take(name, a, b):
    src = check_output(['git', '-C', argv[1], 'show', pin + ':' + base + name + '.lean'])
    print('\n'.join(src.decode().splitlines()[a-1:b]))
print('''import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Function.Iterate
''')
take('Definitions',9,104)
take("Deletion",10,46)
take('PartialAssignments',5,23)
take('Algorithm/Pseudodistributions',11,58)
print('end TractableCSP\nend')
for name in argv[2:] or ['Witness']:
    print((Path(__file__).resolve().parent / (name+'.lean')).read_text())
