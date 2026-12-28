"""Group the pinned dependency closure of the bisection transfer argument into Lean modules."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'Bisection': 'notes/000216-cubic-bisection-tree-bound/lean',
}
modules = {}


def visit(name):
    if name.startswith('Lean.') or name == 'Mathlib' or name in modules:
        return
    path = Path(dirs[name.split('.')[0]], *name.split('.')).with_suffix('.lean')
    src = subprocess.check_output(['git', '-C', root, 'show', f'{pin}:{path}']).decode()
    for dep in re.findall(r'^import (\S+)', src, re.M):
        visit(dep)
    modules[name] = re.sub(r'^import .*\n', '', src, flags=re.M)


def section(name, body):
    print(f'\n-- {name}\nsection\n' + body + '\nend\n' * (1 + body.splitlines().count('noncomputable section')))


visit('Bisection.Transfer.SimpleGraphs')
visit('Bisection.Transfer')
before = len(modules)
visit('Bisection.Rule')

cache = ['Bisection.Run.' + n for n in ('BlueRounds', 'BlueSegments', 'Numbers', 'RedRounds', 'RedSegments')]
other = set()


def cached(name):
    if name.startswith('Lean.') or name in other:
        return
    other.add(name)
    path = Path(dirs['Bisection'], *name.split('.')).with_suffix('.lean')
    src = subprocess.check_output(['git', '-C', root, 'show', f'{pin}:{path}']).decode()
    for dep in re.findall(r'^import (\S+)', src, re.M):
        cached(dep)


for item in cache:
    cached(item)
names = [n for n in modules if n not in other]
assert len(other) == 20 and before == 33 and len(names) == 75
mode = sys.argv[2]
here = Path(__file__).resolve().parent
if mode == 'check':
    print('import Mathlib')
    for name in cache:
        print('import ' + name)
    for name in names:
        section(name, modules[name])
    for name in ('Signs', 'Pair', 'Variance', 'Bound'):
        body = (here / (name + '.lean')).read_text()
        section(name, re.sub(r'^import .*\n', '', body, flags=re.M))
    path = dirs['Bisection'] + '/Bisection/Main.lean'
    main = subprocess.check_output(['git', '-C', root, 'show', f'{pin}:{path}']).decode()
    print('\n'.join(main.splitlines()[13:23]) + '\n')
    print((here / 'Trace.lean').read_text(), end='')
elif mode == 'cache':
    for name in modules:
        if name in other:
            print(name)
else:
    raise ValueError(mode)
