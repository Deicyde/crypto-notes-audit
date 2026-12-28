"""Replay the lower bound in Note 177 with both row definitions."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'LargeCoefficients': 'notes/000177-cutting-planes-need-large-coefficients/lean',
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




for suffix in ('Adversary', 'SmallCoefficients', 'RealCircuits', 'Separation'):
    visit('LargeCoefficients.' + suffix)
visit('Shared.Complexity.Boolean.Compose')
assert len(modules) == 68
mode = sys.argv[2]
here = Path(__file__).resolve().parent
groups = {'Derivations': [], 'Estimates': [], 'Support': [], 'Growth': [], 'Standard': [], 'Argument': []}
for name in modules:
    if name in ('Shared.Complexity.Boolean.Network', 'Shared.Complexity.Boolean.Compose'):
        groups['Argument'].append(name)
    elif name.startswith('Shared.ProofSystems.') and not name.startswith('Shared.ProofSystems.CuttingPlanes'):
        groups['Derivations'].append(name)
    elif name == 'Shared.LinearAlgebra.Positivity':
        groups['Estimates'].append(name)
    elif name.startswith('Shared.LinearAlgebra.') and name not in ('Shared.LinearAlgebra.Positivity', 'Shared.LinearAlgebra.Estimates'):
        groups['Growth'].append(name)
    elif name.startswith('Shared.') or name in ('LargeCoefficients.Game', 'LargeCoefficients.Background.Binary',
        'LargeCoefficients.Game.Instances', 'LargeCoefficients.Background.Agreement',
        'LargeCoefficients.Definitions', 'LargeCoefficients.Statements'):
        groups['Support'].append(name)
    elif name in ('LargeCoefficients.Adversary.SpreadRows', 'LargeCoefficients.Adversary.Shifting',
        'LargeCoefficients.Adversary.Safe', 'LargeCoefficients.Adversary.Extension', 'LargeCoefficients.Adversary',
        'LargeCoefficients.SmallCoefficients', 'LargeCoefficients.RealCircuits', 'LargeCoefficients.Separation'):
        groups['Argument'].append(name)
    else:
        groups['Standard'].append(name)

previous = dict(Estimates='Mathlib', Support='Derivations\nimport Estimates', Growth='Estimates', Standard='Support\nimport Growth', Original='Standard', Revised='Standard')
if mode != 'Derivations':
    print('import ' + previous[mode])


def piece(name):
    return (here / (name + '.lean')).read_text()


def replace_once(s, old, new):
    assert s.count(old) == 1, old
    return s.replace(old, new)


def revise_rows(s):
    s = s[:s.index('/-- Some random member')] + piece('UniformRows') + '\n' + s[s.index('/-- The restriction'):]
    s = replace_once(s, "  refine ⟨I, x, ?_, (unif _).cond _, fun x' h => ((Law.mem_support_cond pos).1 h).2, fun J γ hJ => ?_⟩",
                     """  obtain ⟨S, ne, flat⟩ := uniform_part pos
  refine ⟨I, x, ?_, S, ne, ?_, fun J γ hJ => ?_⟩""")
    s = replace_once(s, "  · rw [Law.pr_cond pos, div_le_iff₀ pos]",
                     """  · intro z hz
    exact ((Law.mem_support_cond pos).1 (by rw [flat, support_unifOn]; exact hz)).2
  · rw [← flat, Law.pr_cond pos, div_le_iff₀ pos]""")
    s = replace_once(s, "small, ν, inside, spread", "small, S, ne, inside, spread")
    s = replace_once(s, "ν.support.exists_min_image a ν.support_nonempty", "S.exists_min_image a ne")
    return replace_once(s, "small.le, ν, fun", "small.le, S, ne, fun")


def revise_extension(s):
    start = s.index('/-- **Lemma 4.7.**')
    first = s[:start] + piece('FixedState') + '\n'
    statement = s[start:s.index('  obtain ⟨x₀, y₀, I, hI, safe, rooted, ⟨ν, inside, spread⟩, dense⟩ := state')]
    return first + statement + """  obtain ⟨x₀, y₀, I, hI, safe, rooted, rows, dense⟩ := state
  obtain ⟨x, hx, y, hy, _, _, safe'⟩ := extend_fixed adm hI safe rooted rows dense J hJ
  exact ⟨x, hx, y, hy, safe'.mono subset_union_right⟩

end LargeCoefficients.Game
"""


def finish():
    f = dirs['LargeCoefficients'] + '/LargeCoefficients/Main.lean'
    s = subprocess.check_output(['git', '-C', root, 'show', f'{pin}:{f}']).decode()
    def span(start, end):
        return s[s.index(start):s.index(end)]
    a = span('namespace LargeCoefficients', 'theorem uniform_family') + piece('Numbering') + '\n'
    b = span('/-- **Theorem 1.1.**', '/-- Coefficients below')
    b = replace_once(b, 'cutting_planes_separation :', 'cutting_planes_separation (printable : Printable) :')
    b = replace_once(b, ':= exists_family', ':= exists_family printable')
    c = span('/-- **Proposition 5.6.**', '/-- **The winner of the game')
    d = s[s.index('/-- **Theorem 1.2.**'):]
    d = replace_once(d, 'circuit_separation :', 'circuit_separation (game_explicit : GameExplicit) :')
    return a + b + c + d


for name in groups.get(mode, groups['Argument']):
    src = modules[name]
    if mode == 'Revised':
        if name == 'LargeCoefficients.Adversary.SpreadRows':
            src = revise_rows(src)
        if name == 'LargeCoefficients.Adversary.Extension':
            src = revise_extension(src)
    section(name, src)
if mode in ('Original', 'Revised'):
    section('LargeCoefficients.Main', finish())
    if sys.argv[3:] == ['trace']:
        print(piece('Trace'))
        if mode == 'Revised':
            print('#check LargeCoefficients.Game.extend_fixed')
            for extra in ('uniform_part', 'fraction_of_rows', 'Game.extend_fixed'):
                print('#print axioms LargeCoefficients.' + extra)
