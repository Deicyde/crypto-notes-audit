"""Compare the executable definitions used by Header.lean to the pinned Git objects."""
from pathlib import Path
import subprocess
import sys

pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
repo = Path(sys.argv[1]).resolve()
here = Path(__file__).resolve().parent
model = (here / 'Header.lean').read_text()
base = 'notes/000162-ram-time-in-less-space/lean/RamSpace/'
for name, i, j in [
    ('Definitions',21,21), ('Definitions',39,78), ('Definitions',99,99),
    ('Background/Strings',15,18), ('LowerBound',19,20),
    ('LowerBound',26,30), ('LowerBound',33,36)
]:
    code = subprocess.check_output(['git','-C',str(repo),'show',pin+':'+base+name+'.lean'],text=True)
    fragment = '\n'.join(code.splitlines()[i-1:j])
    if (name,i) == ('LowerBound',33):
        # This file uses a predicate instead of set-builder notation.
        assert fragment.endswith('}')
        fragment = fragment[:-1].replace('Affordable w','Affordable cubeSpace w')
        fragment = fragment.replace('described d','described universal readWord d')
    assert model.count('\n'+fragment+'\n')==1, (name,i,j)
    print(f'Matched {name}.lean lines {i}-{j}')
