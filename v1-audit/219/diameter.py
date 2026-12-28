"""Group the pinned dependency closure of the diameter theorem into Lean modules."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'PolyhedronDiameter': 'notes/000219-polyhedron-diameter-bound/lean',
}
modules = {}


def visit(name):
    if name == 'Mathlib' or name in modules:
        return
    path = Path(dirs[name.split('.')[0]], *name.split('.')).with_suffix('.lean')
    src = subprocess.check_output(['git', '-C', root, 'show', f'{pin}:{path}']).decode()
    for dep in re.findall(r'^import (\S+)', src, re.M):
        visit(dep)
    modules[name] = re.sub(r'^import .*\n', '', src, flags=re.M)


def section(name, body):
    print(f'\n-- {name}\nsection\n' + body + '\nend\n' * (1 + body.splitlines().count('noncomputable section')))


for base in ('Shared.LinearAlgebra.GrowthTactic', 'PolyhedronDiameter.Polyhedra',
             'PolyhedronDiameter.Abstractions', 'PolyhedronDiameter.PartitionFunction'):
    visit(base)
before = len(modules)
visit('PolyhedronDiameter.Main')
here = Path(__file__).resolve().parent
assert (before, len(modules)) == (23, 33)
mode = sys.argv[2]
assert mode in ('base', 'original', 'revised')
if mode == 'base':
    print('import Mathlib')
    for name in list(modules)[:before]:
        section(name, modules[name])
else:
    print('import Support')
    changes = {'PolyhedronDiameter.PartitionFunction.MeanSize': 'Weighted',
               'PolyhedronDiameter.PartitionFunction.Correlation': 'Overlap'}
    for name in list(modules)[before:]:
        if mode == 'revised' and name in changes:
            label = changes[name]
            text = (here / (label + '.lean')).read_text()
            section(label, re.sub(r'^import .*\n', '', text, flags=re.M))
        else:
            section(name, modules[name])
    trace = (here / 'Trace.lean').read_text()
    print(trace)
    group = ''
    for line in trace.splitlines():
        if line.startswith('  let '):
            group = line.split()[1]
        m = re.match(r'^    `(PolyhedronDiameter\.[^,\]]+)', line)
        if m and group not in (('new', 'extra') if mode == 'original' else ('old',)):
            print('#print axioms ' + m[1])
