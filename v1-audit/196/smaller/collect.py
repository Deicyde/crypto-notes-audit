"""Replay Theorems 1.1, 1.3 and 1.4 of Note 196 and a second proof."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'GroupDiameter': 'notes/000196-symmetric-group-diameter/lean',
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



visit('GroupDiameter.Subgroups')
names = list(modules)
groups = {
    'Laws': ('Mathlib', 0, 18),
    'Spectral': ('Laws', 18, 29),
    'Norms': ('Spectral', 29, 41),
    'Reps': ('Spectral', 41, 59),
    'Actions': ('Norms\nimport Reps', 43, 62),
    'Young': ('Actions', 62, 65),
    'Entries': ('Young', 65, 68),
    'Levels': ('Entries', 68, 70),
    'Growth': ('Laws', 74, 81),
    'Original': ('Levels\nimport Growth', 70, 89),
    'Revised': ('Levels\nimport Growth', 70, 89),
}
mode = sys.argv[2]
here = Path(__file__).resolve().parent
assert len(names) == 89
parent, lo, hi = groups[mode]
print('import ' + parent)


def read(name):
    return (here / (name + '.lean')).read_text()


# Keep the original proposition names in scope for the final implication checks.
props = {
    'ThresholdOrder': 'ReducedOrder',
    'DoublingTheorem': 'ReducedDoubling',
    'DoublingMixesMore': 'ReducedMore',
    'ThirdOfThePoints': 'ReducedThird',
    'WholeGroup': 'ReducedWhole',
    'DiameterFromMixing': 'ReducedMixing',
    'JordanBound': 'ReducedJordan',
}


def lighter(text):
    return text.replace('PastThreshold', 'ReducedThreshold').replace('10 ^ 6', '4096')


def between(text, left, right):
    return text[text.index(left):text.index(right, text.index(left))]


def alternatives():
    print('open Equiv Filter MulAction Real\nnamespace GroupDiameter')
    print(lighter(between(modules['GroupDiameter.Definitions'], 'structure PastThreshold', '/--')))
    for old, new in props.items():
        claim = between(modules['GroupDiameter.Statements'], 'def ' + old + ' :', '/--')
        print(lighter(claim).replace('def ' + old + ' :', 'def ' + new + ' :'))
    print('end GroupDiameter')


def rewrite(name, src):
    if name == 'GroupDiameter.Background.Binomials':
        # Keep the comparisons used for the regular representation.
        src = src[:src.index('/-- For the doubling')] + src[src.index('/-- For the whole group'):]
    if name == 'GroupDiameter.Levels':
        src = src[:src.index('/-- Inequality (8)')] + src[src.index('/-- Doubling the walk'):]
    if name == 'GroupDiameter.Threshold':
        src = src[:src.index('theorem gain_large')] + read('Limits') + '\n' + src[src.index('/-! ## The number'):]
    if name == 'GroupDiameter.Doubling':
        head = src[:src.index('/-- **Low levels.')]
        high = between(src, '/-- **High levels.', '/-- **Giving entries')
        sharp = between(src, 'theorem PositiveDefinite.doubling', '  calc fixedTuples (afterDoubling')
        sharp = sharp.replace('PositiveDefinite.doubling', 'PositiveDefinite.sharp')
        sharp = sharp.replace('(third : 3 * t ≤ n)', '(room : 17*t ≤ 8*n)')
        sharp = sharp.replace('1 + 3 / t := by', '1 + (afterDoubling n t:ℝ)/t^2 + 1/(n:ℝ)^4 := by')
        sharp = sharp.replace('exp (j / 9) / n', 'exp (j / 9) / (n:ℝ)^4')
        sharp = sharp.replace('rw [le_div_iff₀ n_pos]', 'rw [le_div_iff₀ (by positivity)]')
        src = '\n'.join((head, read('Ratio'), high, read('Aggregate'), sharp.rstrip(), read('Finish'),
                        src[src.index('/-- The convolution mixes'):]))
    if name == 'GroupDiameter.Diameter':
        src = src.replace('10 ^ 7', '20481').replace('10⁶', '4096')
    for old, new in props.items():
        src = src.replace(' : ' + old + ' :=', ' : ' + new + ' :=')
    return lighter(src)


if mode == 'Revised':
    alternatives()
for name in names[lo:hi]:
    if mode == 'Reps' and name == names[43]:
        continue
    if mode == 'Actions' and name in names[44:59]:
        continue
    if mode in ('Original', 'Revised') and name in names[74:81]:
        continue
    body = modules[name]
    section(name, rewrite(name, body) if mode == 'Revised' else body)

if mode == 'Revised':
    print(read('Recover'))

if len(sys.argv) == 4:
    assert sys.argv[3] == 'trace' and mode in ('Original', 'Revised')
    print(read('Trace'))
    if mode == 'Revised':
        for prop in ['ReducedThreshold', 'ReducedDoubling', 'ReducedWhole']:
            print('#print GroupDiameter.' + prop)
        extra = 'compare_copies aggregate ReducedThreshold.entryCost_le PositiveDefinite.sharp sharp_doubling recover_doubling recover_more recover_third recover_whole recover_mixing recover_jordan eventual_directed'
    else:
        extra = 'PositiveDefinite.choose_mul_levelTrace_le mul_choose_le_choose_sq low_level giving_entries_back PositiveDefinite.doubling'
    for n in extra.split():
        print('#check GroupDiameter.' + n)
        print('#print axioms GroupDiameter.' + n)
