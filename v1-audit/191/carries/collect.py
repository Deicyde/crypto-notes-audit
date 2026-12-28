"""Read the pinned proof of Theorem 1.3 and assemble both checks."""
from pathlib import Path
import subprocess
import sys

pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve()
folder = 'notes/000191-matrix-mortality-undecidable/lean/MatrixMortality/'
shared = 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/'


def read(path):
    data = subprocess.check_output(['git', '-C', root, 'show', f'{pin}:{path}'])
    assert data == (root / path).read_bytes()
    return data.decode()


def module(name):
    return read(folder + name + '.lean')


def emit(text):
    print('section')
    print(''.join(x for x in text.splitlines(True) if not x.startswith('import ')))
    print('end\n' * (1 + text.splitlines().count('noncomputable section')))


for dep in ['Mathlib', 'Shared.Algebra.Groups.FreeGroup', 'Shared.Complexity.Definitions.Partrec',
            'Shared.Complexity.Definitions.CounterMachine', 'Shared.Complexity.Computability.PartrecTypes',
            'Shared.Complexity.PolyTime.Binary.Int', 'Shared.Complexity.Computability.Minsky']:
    print('import ' + dep)
emit(read(shared + 'Algebra/Groups/ReducedWords.lean'))
for name in ['Definitions', 'Statements', 'Machines', 'SL3/Group', 'SL3/Digits', 'SL3/Carries',
             'Background/Paths', 'SL3/Graph', 'SL3/Free', 'Background/Semigroups', 'SL3/Wrappers',
             'Background/Computing', 'SL3']:
    emit(module(name))

# The multiplication of C, A^a, B^b works at any tail vector.
line = '\n'.join(module('SL3/Carries').splitlines()[75:95])
line = line.replace('leaves_cons', 'at_cons').replace('Leaves ', 'At d ')
line = line.replace('translation (pattern (!j) l)', 'moved (!j) l d')
line = line.replace('simp only [Leaves, pattern, translation_mul, blocks]', 'simp only [At, moved_cons, blocks]')
print((here / 'Endpoint.lean').read_text().replace('-- INSERT THE ONE-BLOCK CALCULATION', line))

# Use the new scalar criterion in both directions of the graph lemma.
graph = '\n'.join(module('SL3/Graph').splitlines()[185:202])
graph = graph.replace('translation_pattern_iff', 'Endpoint.original')
theorem = module('SL3').splitlines()
lift = '\n'.join(theorem[19:28] + theorem[34:48])
print('namespace MatrixMortality.SL3\nopen Complexity Relation')
print('variable {M : CounterMachine 2} {n : ℕ} {g : Affine}')
extra = graph + '\nend MatrixMortality.SL3\n' + lift
for name in ['spells_of_halts', 'halts_of_spells', 'halts_iff_mem', 'specialLinearSemigroup']:
    extra = extra.replace(name, 'scalar_' + name)
print(extra)
print((here / 'Cut.lean').read_text())
print((here / 'Trace.lean').read_text())
