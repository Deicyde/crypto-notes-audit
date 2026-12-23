"""Assemble a Lean check from the pinned upstream declarations and an audit template."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit('Leave Python assertions enabled.')
if len(sys.argv) not in (2, 3):
    raise SystemExit('Usage: python3 check_pinned.py upstream-checkout [output.lean]')

pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
src = Path(sys.argv[1]).resolve()
assert subprocess.check_output(['git', '-C', str(src), 'rev-parse', '--verify', f'{pin}^{{commit}}'], text=True).strip() == pin
here = Path(__file__).resolve().parent
shared = 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared'
sd = 'notes/000160-circuit-size-to-depth/lean/SizeDepth'
def read(name):
    return subprocess.check_output(['git', '-C', str(src), 'show', f'{pin}:{name}']).decode()

def part(name, start, end):
    return '\n'.join(read(name).splitlines()[start-1:end])

enc = f'{shared}/Complexity/Definitions/Encoding.lean'
defs = f'{sd}/Definitions.lean'
conclusion = part(f'{sd}/LowerBound/Reduction.lean', 34, 35)
assert conclusion.endswith(' := by')
regions = {
    'MACHINE': read(f'{shared}/Complexity/Definitions/TuringMachine.lean'),
    'LANG': part(f'{shared}/Complexity/Definitions/Classes.lean', 15, 15),
    'CNF': read(f'{shared}/ProofSystems/CNF.lean'),
    'TREE': part(enc, 17, 67),
    'CODED': part(enc, 75, 84),
    'INSTANCES': part(enc, 98, 100) + '\n' + part(enc, 103, 105),
    'BINARY': part(enc, 132, 134),
    'TIME': part(f'{shared}/Complexity/Timed/Defs.lean', 10, 12),
    'ALTERNATING': part(defs, 23, 81),
    'QBF': part(defs, 85, 106),
    'CONCLUSION': conclusion.removesuffix(' := by'),
}
template = (here / 'PinnedFloor.lean.in').read_text()
for tag, source in regions.items():
    assert template.count(f'@@{tag}@@') == 1
    template = template.replace(f'@@{tag}@@', source)
with tempfile.TemporaryDirectory() as temp:
    scratch = Path(temp)
    (scratch / 'PinnedFloor.lean').write_text(template)
    if len(sys.argv) > 2:
        Path(sys.argv[2]).write_text(template)
    subprocess.run(['lean', '+leanprover/lean4:v4.34.1', '-j1', '-DautoImplicit=false', 'PinnedFloor.lean'],
                   cwd=temp,check=True)
