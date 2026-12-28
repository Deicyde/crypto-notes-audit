"""Replay Theorem 1.1 of Note 218 and a second proof."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'List123': 'notes/000214-list-1-2-3-conjecture/lean',
    'EssentialCovers': 'notes/000218-cube-essential-cover-size/lean',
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



visit('EssentialCovers.Main')
names = list(modules)
assert len(names) == 55
mode = sys.argv[2]
here = Path(__file__).resolve().parent
groups = {
    'Equations': ('Mathlib', 0, 17),
    'Functions': ('Equations', 17, 27),
    'Identity': ('Functions', 27, 32),
    'Routes': ('Identity', 32, 38),
    'Original': ('Routes', 38, 55),
    'Revised': ('Routes', 38, 55),
}
parent, lo, hi = groups[mode]
print('import ' + parent)


def read(name):
    return (here / (name + '.lean')).read_text()


if mode != 'Revised':
    for name in names[lo:hi]:
        section(name, modules[name])
else:
    # Keep the coefficient matrix, removing the original counting argument.
    name = names[39]
    body = modules[name]
    section(name, body[:body.index('/-- If no set is crowded')] + 'end EssentialCovers')
    for i in (40, 41, 45, 46, 48):
        section(names[i], modules[names[i]])
    # Take only the two-copy lemma, proved using ordinary splitting.
    name = names[50]
    body = modules[name]
    section(name, body[:body.index('/-- One variable fewer')] + 'end EssentialCovers')
    print(read('Join'))
    print(read('Sharp'))
    for i in (42, 52):
        section(names[i], modules[names[i]])
    name = names[54]
    section(name, modules[name].split('/-! ## Section 3')[0] + 'end EssentialCovers')
    print(read('Penalty'))

if len(sys.argv) == 4:
    assert sys.argv[3] == 'trace' and mode in ('Original', 'Revised')
    print(read('Trace'))
    if mode == 'Revised':
        print('#print EssentialCovers.Bridge.Weak')
        extra = 'EssentialCovers.Bridge.upgrade EssentialCovers.Bridge.proper_count EssentialCovers.Bridge.covers_splice EssentialCovers.Bridge.splice_count EssentialCovers.Bridge.sum_support EssentialCovers.Bridge.weak_of_splitting EssentialCovers.Bridge.extra_row EssentialCovers.Bridge.full_support'
    else:
        extra = 'EssentialCovers.enough_columns EssentialCovers.exists_survives List123.counting_criterion List123.canBeMet_of_count List123.hasMonomialDividing_of_count List123.hasFullPermanentRank_of_count List123.exists_mem_of_surplus_neg List123.sum_occurring_submodular'
    for n in extra.split():
        print('#check ' + n)
        print('#print axioms ' + n)
