"""Pinned, unaltered definitions for the lower bounds. No theorem imports."""
from pathlib import Path
import subprocess, sys
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
root = Path(sys.argv[1])
note = 'notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/'
common = 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/'
def show(path,*ranges):
    data = subprocess.check_output(['git','-C',str(root),'show',pin+':'+path+'.lean']).decode().splitlines()
    for i,j in ranges:
        print('\n'.join(data[i-1:j])+'\n')

print('''import Mathlib.Algebra.BigOperators.Module
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Finset.Update
noncomputable section''')
show(common+'Probability/Definitions',(17,23))
show(common+'Quantum/Definitions/Degree',(8,20))
show(note+'Definitions/ProductSpaces',(13,36),(47,54),(94,123),(128,128))
print('end AaronsonAmbainis')
show(note+'Statements/DisjointSupports',(12,12),(25,38),(55,60))
print('end AaronsonAmbainis\nend')
