"""Join the two upstream proof files with the generator-domain audit."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
root = Path(sys.argv[1]).resolve()
audit = Path(sys.argv[2]).resolve()
legal = (audit / 'audit-dec27/alt160/Legal.lean').read_bytes()
assert hashlib.sha1(b'blob ' + str(len(legal)).encode() + b'\0' + legal).hexdigest() == '86c77bd7fd3ba71879ba8b74bb1a355881b32bec'
bodies = []
for name in ['Speedup', 'LowerBound']:
    path = f'notes/000160-circuit-size-to-depth/lean/SizeDepth/RAM/{name}.lean'
    data = subprocess.check_output(['git', '-C', root, 'show', f'{pin}:{path}']).decode()
    print(*re.findall(r'^import .*', data, re.M), sep='\n')
    bodies.append(re.sub(r'^import .*\n', '', data, flags=re.M))
print('import Shared.Complexity.Machines.PSPACE')
for body in bodies:
    print('section')
    print(body)
    print('end\n' * (1 + body.splitlines().count('noncomputable section')))
lines = legal.decode().splitlines()
for first, last in [(11, 23), (31, 38), (39, 53), (103, 186), (204, 208)]:
    print('\n'.join(lines[first-1:last]))
print('end SizeDepth.LegalCalls\nend')
for name in ['Calls', 'Transfer', 'Promise', 'Control', 'Trace']:
    print((here / (name + '.lean')).read_text())
