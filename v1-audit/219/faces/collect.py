"""Replay Theorem 1.1 of Note 219 and a second proof."""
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



visit('PolyhedronDiameter.Main')
names = list(modules)
assert len(names) == 33
mode = sys.argv[2]
here = Path(__file__).resolve().parent
groups = {
    'Geometry': ('Mathlib', range(13)),
    'Growth': ('Mathlib', range(14, 22)),
    'Round': ('Geometry\nimport Growth', range(22, 31)),
    'Original': ('Round', [13, 31, 32]),
    'Revised': ('Round', [13, 31, 32]),
}
parent, indices = groups[mode]
print('import ' + parent)


def read(name):
    return (here / (name + '.lean')).read_text()


for index in indices:
    name = names[index]
    body = modules[name]
    if mode == 'Revised' and index == 13:
        print(read('Links'))
        body = body.split('/-- Lemma 9.2 for one polyhedron.')[0]
        body += read('Basis') + read('Faces') + read('Rank') + '\nend PolyhedronDiameter'
    if mode == 'Revised' and index == 32:
        body = body.replace('polyhedron_bound', 'diameter_from_links')
        body = body.replace('hQ.dim_le', 'hQ.dim_from_basis').replace('hQ.ediam_lt', 'hQ.by_links')
    section(name, body)

if mode == 'Revised':
    print(read('Excess'))

if len(sys.argv) == 4:
    assert sys.argv[3] == 'trace' and mode in ('Original', 'Revised')
    print(read('Trace'))
    if mode == 'Revised':
        extra = 'IsLabeling.link_bound IsLabeling.common_dist IsLabeling.pair_bound IsLabeling.trim_diameter Inequalities.extend_at Inequalities.full_at IsPolyhedron.trim IsPolyhedron.by_links IsPolyhedron.dim_from_basis diameter_from_links Inequalities.restricted_basis Inequalities.on_section Inequalities.rank_bound Inequalities.section_diameter excess_bound fixed_excess zero_excess uniform_excess asymptotic_excess'
    else:
        extra = 'polyhedron_bound IsPolyhedron.dim_le IsPolyhedron.ediam_lt'
    for n in extra.split():
        print('#check PolyhedronDiameter.' + n)
        print('#print axioms PolyhedronDiameter.' + n)
