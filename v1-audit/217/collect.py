"""Replay Theorem 1.1 of Note 217 and a second proof."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'HypercubeSlicing': 'notes/000217-hypercube-slicing-lower-bound/lean',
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



for name in ('Slicing.Experiment', 'Background.Pairing', 'Logarithm', 'Slicing', 'Parity.GatesAndWires', 'Geometry'):
    visit('HypercubeSlicing.' + name)
names = list(modules)
assert len(names) == 36
mode = sys.argv[2]
here = Path(__file__).resolve().parent
groups = {
    'Laws': ('Mathlib', 0, 12),
    'CubeBase': ('Laws', 12, 23),
    'Limits': ('CubeBase', 23, 27),
    'Selection': ('Limits', 28, 29),
    'Original': ('Limits', 27, 36),
    'Revised': ('Selection', 29, 36),
}
parent, lo, hi = groups[mode]
print('import ' + parent)


def read(name):
    return (here / (name + '.lean')).read_text()


statements = (
    'VertexOnFewSlicedEdges ManyHyperplanesNeeded VertexOnFewAffinelySlicedEdges '
    'ManyAffineHyperplanesNeeded EveryBitFeedsManyGates ParityNeedsManyGatesAndWires '
    'AdmissibleExponentsFindVertex'
).split()


def stronger(s):
    for prop in statements:
        s = s.replace(prop, prop + 'Improved')
    return s.replace('49 *', '11 *').replace('98 *', '22 *')


if mode == 'Revised':
    for piece in ('Energy', 'Combined', 'Average'):
        print(read(piece))
    print('namespace HypercubeSlicing\nopen Finset Real Filter Topology Complexity Classical')
    for prop in statements:
        src = modules['HypercubeSlicing.Statements']
        start = src.index('def ' + prop + ' : Prop')
        statement = src[start:src.index('\n\n', start)]
        print(stronger(statement) + '\n')
    print('end HypercubeSlicing')

for name in names[lo:hi]:
    body = modules[name]
    if mode == 'Selection':
        body = (body[:body.index('/-! ## Step 1:')] +
                body[body.index('/-! ## Step 2:'):body.index('/-! ## The lemma')] + 'end HypercubeSlicing\n')
    if mode == 'Revised':
        if name == 'HypercubeSlicing.Slicing':
            body = body[body.index('namespace HypercubeSlicing'):]
            body = body[:body.index('/-- One direction:')] + body[body.index('/-- All directions:'):]
            body = body[:body.index('  · calc n ≤ 49')] + read('Last') + '\nend HypercubeSlicing\n'
            body = body.replace('12 *', '(5/2) *').replace('48 *', '10 *')
        body = stronger(body)
    section(name, body)

if len(sys.argv) == 4:
    assert sys.argv[3] == 'trace' and mode in ('Original', 'Revised')
    print(read('Trace'))
    for prop in statements:
        print('#print HypercubeSlicing.' + prop + ('Improved' if mode == 'Revised' else ''))
    if mode == 'Revised':
        extra = 'cut_energy slab_energy endpoint_energy lower_cost combine_energy draw_energy charge_edges'
    else:
        extra = 'quotient_reveals quotient_keeps_weight pr_hidden_le pr_sliced_of_large_spread_le le_Inf_of_thin_slab le_Inf_quotient pr_smallSpread_le'
    for n in extra.split():
        print('#print axioms HypercubeSlicing.' + n)
