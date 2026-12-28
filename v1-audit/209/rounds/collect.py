"""Replay Theorem 1.2 of Note 209 and a second proof."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'OrDegree': 'notes/000209-or-probabilistic-degree-real/lean',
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



visit('OrDegree.Main')
names = list(modules)
assert len(names) == 82
mode = sys.argv[2]
here = Path(__file__).resolve().parent
groups = {
    'Laws': ('Mathlib', range(21)),
    'Estimates': ('Mathlib', [21, 43, 44, 45, 46, 51, 62, 63, 64]),
    'Mixtures': ('Laws\nimport Estimates', [*range(22, 41), 42, 47, 48]),
    'Numbers': ('Laws\nimport Estimates', [52, 53, 57, 65, 66]),
    'Original': ('Mixtures\nimport Numbers', [41, 49, 50, 54, 55, 56, 58, 59, 60, 61, 67]),
    'Revised': ('Mixtures\nimport Numbers', [41, 49, 50, 54, 55, 56, 58, 59, 60, 61, 67]),
}
parent, indices = groups[mode]
print('import ' + parent)


def read(name):
    return (here / (name + '.lean')).read_text()


for index in indices:
    name = names[index]
    body = modules[name]
    if mode == 'Revised':
        if index == 41:
            body = body.replace('its union is a support of degree','every candidate derivative has degree at most')
            body = body.replace('low_degree : IsSupport (3 * (κ * b)) (derivUnion κ Q life D)',
                                'low_degree : ∀ W ∈ candidates κ life D, HasCubeDegreeLE (Q.deriv W) (3 * (κ * b))')
            body = body[:body.index('open Classical in\n/-- The unions')] + read('Integer') + '\n\n' + body[body.index('theorem card_admissibleUnions_le'):]
        if index == 49:
            body = body.replace('exact ⟨hD.nonempty, hD.low_degree⟩',
                                'exact ⟨hD.nonempty, .biUnion fun W hw => ⟨_, hD.low_degree W hw, rfl⟩⟩')
        if index == 50:
            body = body.replace('low_degree := .biUnion fun W hW =>\n    ⟨_, (degree_deriv_of_mem_candidates best hW).mono (by have := Nat.le_mul_of_pos_right κ hb; omega), rfl⟩',
                                'low_degree := fun W hW => (degree_deriv_of_mem_candidates best hW).mono (by have := Nat.le_mul_of_pos_right κ hb; omega)')
        body = body.replace('Admissible', 'DerivativeTest')
        if index == 54:
            print(read('Geometric'))
            body = (body[:body.index('/-- Jensen')] + body[body.index('variable {ι'):body.index('/-- **Theorem 5.1.**')]
                    + read('Unbounded') + '\nend OrDegree\n')
        body = body.replace('le_pr_scaleMixture', 'paper_scales')
    section(name, body)


def excerpt(name, pairs):
    path = Path(dirs['OrDegree'], 'OrDegree', name + '.lean')
    lines = subprocess.check_output(['git', '-C', root, 'show', f'{pin}:{path}']).decode().splitlines()
    for lo, hi in pairs:
        part = '\n'.join(lines[lo-1:hi])
        print(part.replace('le_pr_scaleMixture', 'paper_scales') if mode == 'Revised' else part)


if mode in ('Original', 'Revised'):
    print('section')
    excerpt('Sanity', [(7, 11), (23, 23), (59, 113)])
    print('end OrDegree\nend')
    excerpt('Main', [(8, 58), (73, 73)])

if len(sys.argv) == 4:
    assert sys.argv[3] == 'trace' and mode in ('Original', 'Revised')
    print(read('Trace'))
    if mode == 'Revised':
        extra = 'paper_scales conditional_tangent average_true true_budget interior_mass geometric_sum finite_transfer Printed.toTest DerivativeTest.toPrinted shift_up guess_conditions derivative_criterion true_loss no_loss_later'
    else:
        extra = 'mul_exp_le_ex le_pr_scaleMixture'
    for item in ('DerivativeTest Printed shiftGuess geometric spent' if mode == 'Revised' else 'Admissible').split():
        print('#print OrDegree.' + item)
    for n in extra.split():
        print('#check OrDegree.' + n)
        print('#print axioms OrDegree.' + n)
