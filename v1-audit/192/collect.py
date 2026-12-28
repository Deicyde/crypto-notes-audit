"""Check the two main theorem statements in Note 192 and their logical connection."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'WordEquations': 'notes/000192-word-equations-length-undecidable/lean',
}
modules = {}


def visit(name):
    if name == 'Mathlib' or name in modules:
        return
    path = Path(dirs[name.split('.')[0]], *name.split('.')).with_suffix('.lean')
    src = subprocess.check_output(['git', '-C', root, 'show', f'{pin}:{path}']).decode()
    # The proof in Reduction needs only the ordering and sum lemmas.
    if name == "WordEquations.Reduction":
        src = src.replace('import Shared.Complexity.PolyTime.Calculus.Finset',
                          'import Shared.Complexity.PolyTime.Calculus.Coded')
    if name == 'Shared.Complexity.PolyTime.Calculus.Coded':
        src = ('import Shared.Complexity.Definitions.Encoding\n' +
               src[src.index('noncomputable section'):src.index('/-- The codes increase')] +
               'end Instances\nend Complexity\n')
    for dep in re.findall(r'^import (\S+)', src, re.M):
        visit(dep)
    modules[name] = re.sub(r'^import .*\n', '', src, flags=re.M)


def section(name, body):
    print(f'\n-- {name}\nsection\n' + body + '\nend\n' * (1 + body.splitlines().count('noncomputable section')))


visit("WordEquations.Statements")
visit("WordEquations.Background.Substitution")
statements = list(modules)
visit("WordEquations.Translation")
visit("WordEquations.Reduction")
assert len(modules) == 17
mode = sys.argv[2]
if mode == 'Interface':
    print('import Mathlib')
    for name in statements:
        section(name, modules[name])
elif mode == 'Construction':
    print('import Interface')
    for name in modules:
        if name not in statements:
            section(name, modules[name])
else:
    raise ValueError(mode)
