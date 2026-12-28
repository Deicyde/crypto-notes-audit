"""Group the pinned dependency closure of the quantum entropy proof into Lean modules."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'QuantumEntropy': 'notes/000220-quantum-entropy-new-inequality/lean',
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




visit('Shared.LinearAlgebra.OperatorNorm')
visit('QuantumEntropy.Cones')
assert len(modules) == 71
mode = sys.argv[2]
groups = {'Tactics': [], 'Support': [], 'More': [], 'Setting': [], 'Original': []}
for name in modules:
    if name == 'Shared.LinearAlgebra.Positivity':
        target = 'Tactics'
    elif name.startswith('Shared.') or name in ('QuantumEntropy.Statements','QuantumEntropy.Definitions'):
        target = 'More' if 'Shared.Quantum.Entropy.Marginals' in groups['Support'] else 'Support'
    elif name in ('QuantumEntropy.Penalty', 'QuantumEntropy.Inequality', 'QuantumEntropy.Cones'):
        target = 'Original'
    else:
        target = 'Setting'
    groups[target].append(name)
previous = dict(Tactics='Mathlib', Support='Tactics', More='Support', Setting='More', Original='Setting')
here = Path(__file__).resolve().parent
def piece(name):
    return (here / (name + '.lean')).read_text()


def amend(name, text):
    if name == 'QuantumEntropy.Penalty':
        return text[:text.index('/-- **Lemma 7.2**')] + piece('Rows') + '\n' + text[text.index('/-! ## The basic inequalities'):]
    if name == 'QuantumEntropy.Inequality':
        opening = text[:text.index('/-- **The argument of Zhang')]
        end = text[text.index('theorem originals_eq_image'):text.index('theorem inequality_holds')]
        end = end.replace('zhangYeung_of_copies','audit_copies').replace('sample.zhangYeung','sample.audit_swap').replace('92','84')
        return opening + piece('Swap') + '\n' + end + piece('Finish')
    return text


base = 'Original' if mode == 'Revised' else mode
print('import ' + previous[base])
for name in groups[base]:
    section(name, amend(name, modules[name]) if mode == 'Revised' else modules[name])
if sys.argv[3:] == ['trace']:
    assert base == 'Original'
    print(piece('Trace'))
    names = (here / (mode + '.names.txt')).read_text().split()
    for name in names:
        print('#print axioms QuantumEntropy.' + name)
