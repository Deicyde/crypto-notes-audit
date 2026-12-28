"""Group the pinned dependency closure of the modulo orientation thresholds into Lean modules."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'CircularFlows': 'notes/000215-modulo-orientations-from-networks/lean',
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


for base in ('CircularFlows.OddCuts', 'CircularFlows.SimpleGraphs', 'CircularFlows.Counterexamples.Cliques'):
    visit(base)
before = len(modules)
visit('CircularFlows.Counterexamples')
here = Path(__file__).resolve().parent
mode = sys.argv[2]
assert before == 45 and len(modules) == 48
assert mode in ('base', 'original', 'revised')
if mode == 'base':
    print('import Mathlib')
    for name in list(modules)[:before]:
        section(name, modules[name])
else:
    print('import Support')
    for name in list(modules)[before:]:
        src = modules[name]
        if mode == 'revised' and name.endswith('.Wheel'):
            src = src[:src.index('/-- A walk with steps')] + src[src.index('/-! ## The wheel'):]
            src = (src[:src.index('theorem wheel_not_hasModuloOrientation')] + 'section\n'
                   + (here / 'Rim.lean').read_text() + '\nend\n\n'
                   + src[src.index('/-! ## Its edge-connectivity'):])
        section(name, src)
    trace = (here / 'Trace.lean').read_text()
    print(trace)
    group = ''
    for line in trace.splitlines():
        if line.startswith('  let '):
            group = line.split()[1]
        m = re.match(r'^    `(CircularFlows\.[^,\]]+)', line)
        if m and group not in (('new', 'extra') if mode == 'original' else ('old',)):
            print('#print axioms ' + m[1])
