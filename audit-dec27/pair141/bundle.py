"""Rebuild the two adaptations, then put the nine modules in dependency order.
The bodies, including all theorem statements and proofs, pass through unchanged.
"""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
upper = here.parent/'limit141'
rings = here.parent/'rings141'
out = Path(sys.argv[2])
subprocess.run([sys.executable,'-I','-B',str(upper/'assemble.py'),sys.argv[1],str(out)],check=True)
for name in ['Covered.lean','Proof.lean']:
    assert (out/name).read_bytes()==(upper/name).read_bytes()
corollary = (upper/'BinaryRings.lean').read_text()
for name,start,stop in [('Projection',6,None),('Family',5,54)]:
    excerpt = corollary.split('-- Begin '+name+'\n')[1].split('-- End '+name)[0]
    assert excerpt==''.join((rings/(name+'.lean')).read_text().splitlines(True)[start-1:stop])
files = [upper/name for name in ('Glue.lean','Terminal.lean','Covered.lean','Proof.lean','BinaryRings.lean')]
files += [rings/'Condition.lean',here/'Language.lean',here/'Rows.lean',here/'Bridge.lean']
imports = {}
bodies = []
available = set()
for file in files:
    body = []
    for line in file.read_text().splitlines(True):
        if line.startswith('import '):
            name = line[7:].strip()
            if name.startswith('TractableCSP.'):
                imports[name] = True
            else:
                assert name in available, name
        else:
            body.append(line)
    available.add(file.stem)
    bodies.append('-- '+file.name+'\n'+''.join(body)+'\n')
    if file.stem in {'Glue','Terminal','Covered','Proof','Condition','Language'}:
        bodies.append('end\n')
print(''.join('import '+name+'\n' for name in imports))
print('\n'.join(bodies))
