"""Group the pinned dependency closure of the partition rank proof into Lean modules."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'PartitionRank': 'notes/000211-partition-rank-vs-analytic-rank/lean',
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




for name in ('Taylor.Decomposition', 'Halving.Degrees', 'Solutions.Interpolation',
             'Finish.Extension', 'Forms.AsMaps', 'Statements', 'Background.Entropy'):
    visit('PartitionRank.' + name)
for name in ('LinearAlgebra.RankBlocks', 'LinearAlgebra.Estimates', 'Algebra.MvPolynomial.Dimension'):
    visit('Shared.' + name)
before = len(modules)
visit('PartitionRank.Main')

assert before == 58 and len(modules) == 68
here = Path(__file__).resolve().parent
mode = sys.argv[2]


def piece(file):
    return (here / (file + '.lean')).read_text()


def amend(name, body):
    # Index by the one-based lines in the original, including imports.
    path = Path(dirs['PartitionRank'], *name.split('.')).with_suffix('.lean')
    src = subprocess.check_output(['git', '-C', root, 'show', f'{pin}:{path}']).decode()
    rows = src.splitlines(keepends=True)
    def take(a, b=None):
        return ''.join(l for l in rows[a-1:b] if not l.startswith('import '))
    n = name.removeprefix('PartitionRank.')
    if n == 'Halving.Family':
        return (take(1, 74) + take(77, 81) +
                '  pool : entropy K μ (·.u) + 2 ^ d * (d * card σ - (1 + η) * ∑ i, F.stepRank μ i) ≤\n'
                '    entropy K μ (fun ω => (ω.u, ω.jet))\n' + take(88))
    if n == 'Solutions.BoundedDegree':
        return (take(1, 106) + take(109, 111).replace('solutions_nearly_fill', 'audit_jet_grid')
                + take(114, 130) + take(134))
    if n == 'Halving.Construction':
        return (take(1, 96).replace('solutions_nearly_fill', 'audit_jet_grid') +
                '  refine ⟨?_, ?_, ?_⟩\n' + take(98, 108) +
                '  · have one (i : Fin d) : 2 ^ d * (card σ - (1 + tolerance d) * F.stepRank (atRandomPoint ν) i) ≤\n'
                '        condEntropy K (atRandomPoint ν) (·.jet i) (fun ω => (ω.u, tailFrom (i + 1) ω.jet)) := by\n'
                '      have lower := ν.ex_mono_support fun ω hω => fill i ω hω\n' +
                ''.join('  ' + l for l in rows[114:117]) +
                '    rw [entropy_chain_tuple, add_le_add_iff_left]\n'
                '    simpa [← Finset.mul_sum, Finset.sum_sub_distrib] using Finset.sum_le_sum (s := .univ) fun i _ => one i\n'
                + take(118))
    if n == 'Halving.Ranks':
        return (take(1, 20) + '\n' + piece('Gaps') + take(26, 39) +
                piece('Charge') + '\nend PartitionRank\n')
    if n == 'Halving.Defect':
        return (take(1, 20) + take(39, 51) + take(54, 55).replace('excess_add_defect_le', 'audit_pool') +
                '      (∑ j, F.audit_gap μ j) + ' + take(56, 56).lstrip() +
                '  rw [F.audit_sum]\n' + take(57, 57) +
                '  linarith [h.pool, h.entropy_jet_le]\n' + take(59))
    if n == 'Halving':
        return take(1, 28) + piece('Budget') + piece('Chance') + '\nend PartitionRank\n'
    if n == 'Finish.Repeat':
        return take(1, 13) + piece('Descent') + take(46)
    return body


if mode == 'base':
    print('import Mathlib')
    for name in list(modules)[:before]:
        section(name, modules[name])
elif mode in ('original', 'revised', 'partial'):
    print('import Support')
    for name in list(modules)[before:]:
        if mode == 'partial' and name == 'PartitionRank.Halving':
            break
        section(name, modules[name] if mode == 'original' else amend(name, modules[name]))
else:
    raise ValueError(mode)

if len(sys.argv) == 4 and sys.argv[3] == 'trace' and mode in ('original', 'revised'):
    trace = piece('Trace')
    print(trace)
    group = ''
    for line in trace.splitlines():
        if line.startswith('  let '):
            group = line.split()[1]
        match = re.match(r'^    \x60(PartitionRank\.[^,\]]+)', line)
        if match and group != ('old' if mode == 'revised' else 'new'):
            print('#print axioms ' + match[1])
        if mode == 'revised' and group == 'new' and line.endswith('Map.audit_descent]'):
            print('#print axioms PartitionRank.audit_frequency')
            print('#print axioms PartitionRank.Tensor.audit_simultaneous')
