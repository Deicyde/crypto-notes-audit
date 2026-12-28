"""Replay the local dimension argument and both uses of the cover count."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'HyperbolicNonsofic': 'notes/000193-non-sofic-hyperbolic-group/lean',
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




visit('HyperbolicNonsofic.TrueCovers')
visit('HyperbolicNonsofic.SoficApproximations')
assert len(modules) == 43
mode = sys.argv[2]
groups = {'Support': [], 'Original': []}
# Polynomial.X must be used before the complex named X comes into scope.
for name in modules:
    groups['Support' if name.startswith('Shared.') else 'Original'].append(name)
early = ['HyperbolicNonsofic.VertexCount.' + n for n in ('Independence', 'Exponents')]
groups['Original'] = early + [n for n in groups['Original'] if n not in early]
previous = dict(Support='Mathlib', Original='Support')
here = Path(__file__).resolve().parent
def piece(name):
    return (here / (name + '.lean')).read_text()


def amend(name, text):
    key = name.removeprefix('HyperbolicNonsofic.')
    if key == 'VertexCount.Independence':
        x = text.index('/-- The products of a monomial')
        text = text[:x] + piece('Triangular') + '\n' + text[text.index('theorem linearIndependent_monomials'):]
        text = text.replace('(shift : F → F → ι → F)', '''(d : ι) (shift : F → F → F → ι → F)
    (fixed : ∀ x y t, shift x y t d = shift x y 0 d)''')
        text = text.replace('z + shift x y)', 'z + shift x y (z d))')
        text = text.replace('linearIndependent_prod_of_forall fun l => digits (shift p.1 p.2 l)',
                            'audit_fibre digits d (shift p.1 p.2) (fixed p.1 p.2)')
    elif key == 'VertexCount.Exponents':
        text = text.replace('Q * ∑ l, weight l', '(Q - 1) * ∑ l, weight l').replace('≤ Q by omega', '≤ Q - 1 by omega')
    elif key == 'VertexCount.LocalCode':
        text = text[:text.index("/-- The paper's `ρ_ik`")] + '''/-- Lower bounds from the new monomials. -/
def ρ (i : Fin 3) : ℚ :=
  if i = 0 then 1057095169 / 4294967296 else 4261608961 / 17179869184

end HyperbolicNonsofic
'''
    elif key == 'VertexCount.Monomials':
        text = text.replace('end Extra', piece('Shear') + '\nend Extra')
        text = text.replace('v.type) (w g)', 'v.type) (small g)').replace('(fun l : Extra i => power l)', '(fun _ : Extra i => 1)')
        text = text.replace('(power ·) (g.z ·) fun _ => bar (g.x (v.type + 1))', '(fun _ => 1) (g.z ·) (slope g)')
        text = text.replace('funext (w_row g t)', 'funext (small_row g t)').replace('funext (w_column g t)', 'funext (small_column g t)')
        text = text.replace('fun x y (l : Extra v.type) => bar y * x ^ power l', '''(first v.type)
      (fun x y a l => (if l.val = 3 then a else bar y) * x) (by simp [first_ne])''')
    elif key == 'VertexCount':
        text = text.replace('(fun l : Extra i => power l)', '(fun _ : Extra i => 1)')
        text = text.replace('of degrees 1 and 2', 'both of degree 1')
        text = re.sub('  have degrees : .*\n', '', text).replace('number, degrees', 'number')
    elif key == 'CoverCount':
        x = text.index('theorem many_errors')
        y = text.index('  have squeeze')
        z = text.index('/-! ## The same')
        fresh = text[x:z].replace('many_errors', 'audit_errors').replace('119 *', '1007090179 *').replace('1024 *', '8589934592 *')
        fresh = fresh.replace('3 / 4 - 9 / 1024', '5 / 8 + 1007090179 / 8589934592')
        text = text[:x] + fresh + text[x:y] + '  have := audit_errors hI p β\n  omega\n\n' + text[z:]
    return text


base = 'Original' if mode == 'Revised' else mode
print('import ' + previous[base])
for name in groups[base]:
    section(name, amend(name, modules[name]) if mode == 'Revised' else modules[name])
if mode in ('Original', 'Revised') and sys.argv[3:] != ['bare']:
    assert base == 'Original'
    print(piece('Trace'))
    names = (here / (mode + '.names.txt')).read_text().split()
    for name in names:
        print('#print axioms HyperbolicNonsofic.' + name)
