"""Replay both proofs of Theorem 1.2 at the audited revision of Note 195."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'Lueck': 'notes/000195-lueck-approximation-fails/lean',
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




visit('Lueck.Theorem')
visit('Lueck.Example.Ring')
visit('Lueck.Statements')
assert len(modules) == 48
mode = sys.argv[2]
groups = {'Support': [], 'Geometry': [], 'Original': [], 'Revised': []}
for name in modules:
    if name in ('Shared.Algebra.Fields.Trace','Lueck.FewSolutions'):
        groups['Original'].append(name)
    elif name == 'Lueck.Example.Ring':
        groups['Revised'].append(name)
    elif name == 'Lueck.Theorem':
        continue
    elif name.startswith('Shared.') or name.startswith(('Lueck.Definitions.', 'Lueck.Background.', 'Lueck.Groups.', 'Lueck.Nullity.')) or name == 'Lueck.Matrix':
        groups['Support'].append(name)
    else:
        groups['Geometry'].append(name)

previous = dict(Support='Mathlib', Geometry='Support', Original='Geometry', Revised='Geometry')
here=Path(__file__).resolve().parent
def piece(name):
    return (here / (name + '.lean')).read_text()


print('import ' + previous[mode])
for name in groups[mode]:
    section(name, modules[name])

if mode in ('Original', 'Revised'):
    body = modules['Lueck.Theorem']
    if mode == 'Revised':
        def span(a, b):
            return body[body.index(a):body.index(b)]
        body = (body[:body.index('/-- The chain `Nₘ ∩ Kⱼ`')]
                + span('theorem isPChain_congruenceChain', 'theorem isPChain_unwoundChain')
                + span('/-- Many solutions,', '/-- Few solutions,')
                + span('/-- Along `Nₘ` the limit', '/-- Along `Nₘ ∩ Kₘ`')
                + piece('Rings') + '\n'
                + span('/-- Every prime has a setting', '/-- Theorem 1.2 over the field')
                + piece('Finish') + '\n' + body[body.index('/-- A matrix whose nullities'):])
    section('Lueck.Theorem', body)
    main = subprocess.check_output(['git','-C',root,'show',pin+':'+dirs['Lueck']+'/Lueck/Main.lean']).decode()
    first = main[main.index('universe u v'):main.index('theorem betti_growth_depends_on_chain')]
    section('Lueck.Main', first + 'end Lueck\n')
    if sys.argv[3:] == ['trace']:
        print(piece('Trace'))
        for name in (here / (mode + '.names.txt')).read_text().split():
            print('#print axioms Lueck.' + name)
