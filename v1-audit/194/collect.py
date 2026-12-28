"""Replay Theorem 1.2 of Note 194 and a second proof."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'RelationGap': 'notes/000194-wall-d2-counterexample/lean',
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


visit('RelationGap.Gap')
names = list(modules)
assert len(names) == 26
mode = sys.argv[2]
here = Path(__file__).resolve().parent
groups = {
    'Algebra': ('Mathlib', 0, 10),
    'Tower': ('Algebra', 10, 17),
    'Vertices': ('Algebra', 17, 19),
    'Local': ('Tower\nimport Vertices', 21, 24),
    'Original': ('Tower\nimport Vertices', 19, 26),
    'Revised': ('Local', 25, 26),
}
parent, lo, hi = groups[mode]
print('import ' + parent)


def read(name):
    return (here / (name + '.lean')).read_text()


for name in names[lo:hi]:
    body = modules[name]
    if mode == 'Local':
        if name == 'RelationGap.Group.Gluing':
            body = body[:body.index('/-! ## Free subgroups')] + 'end RelationGap.G\n'
        elif name == 'RelationGap.Group.Tape':
            body = body[:body.index('/-! ## The finite groups act freely')] + body[body.index('variable (Z) in\n/-- The head is at 0'):]
        elif name == 'RelationGap.Group.Peeling':
            body = body[:body.index('/-- A perfect subgroup does nothing')] + 'end RelationGap.Tape\n'
        else:
            raise ValueError(name)
    if mode == 'Revised':
        assert name == 'RelationGap.Gap'
        for piece in ('Steps', 'Segment'):
            print(read(piece))
        old = '''  rw [G.eq_bot_of_perfect _ (fg_map fg _) (.map _), mem_bot] at this
  simpa [this] using G.orderOf_a'''
        assert body.count(old) == 1
        body = body.replace(old, '''  have perf : Group.IsPerfect (P.map e.toMonoidHom) := .map _
  exact Tape.exclude (P := P.map e.toMonoidHom) (fg_map fg _) this''')
    section(name, body)

if mode == 'Revised':
    print(read('Endpoint'))
if len(sys.argv) == 4:
    assert sys.argv[3] == 'trace' and mode in ('Original', 'Revised')
    print(read('Trace'))
    if mode == 'Revised':
        for n in 'Tape.segment_exact Tape.suffix_bound Tape.exclude obstruction_from_tower'.split():
            print('#check RelationGap.' + n)
        extra = 'three_steps Tape.layer_add Tape.advance Tape.advance_many Tape.cutoff Tape.a_outside Tape.exclude Tape.quaternion Tape.gain Tape.survives Tape.clear_first Tape.shifted_fails Tape.segment_exact Tape.suffix_bound direct_order obstruction_from_tower'
    else:
        extra = 'G.eq_bot_of_perfect G.orderOf_a G.isFreeGroup Tape.isFreeGroup_of_fixes Tape.peel Tape.smul_eq_of_perfect'
    for n in extra.split():
        print('#print axioms RelationGap.' + n)
