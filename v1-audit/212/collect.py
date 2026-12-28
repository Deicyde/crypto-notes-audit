"""Replay Theorem 1.3 of Note 212 and a second proof."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
dirs = {
    'Shared': 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared',
    'Froberg': 'notes/000212-weak-froberg-conjecture/lean',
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


visit('Froberg.CharacteristicTwo')
names = list(modules)
assert len(names) == 31
mode = sys.argv[2]
here = Path(__file__).resolve().parent
groups = {
    'Rings': ('Mathlib', 0, 15),
    'Operators': ('Rings', 15, 20),
    'Trip': ('Operators', 20, 30),
    'ShortOperators': ('Rings', 15, 20),
    'ShortTrip': ('ShortOperators', 20, 30),
    'Isolated': ('ShortTrip', 30, 31),
    'Original': ('Trip', 30, 31),
    'Revised': ('Trip', 30, 31),
}
parent, lo, hi = groups[mode]
print('import ' + parent)


def read(name):
    return (here / (name + '.lean')).read_text()


for name in names[lo:hi]:
    body = modules[name]
    if mode == 'ShortOperators' and name == 'Froberg.Elementary.Comparison':
        body = body[:body.index('/-- **The ratios never drop.')] + 'end Froberg\n'
    if mode == 'ShortTrip' and name == 'Froberg.CharacteristicTwo.AddingVariable':
        first = body[:body.index('/-! ## Renaming the variables')]
        series = body[body.index('namespace SquareZeroTuple'):body.index('/-- The same tuple')]
        body = first + series + 'end SquareZeroTuple\nend Froberg\n'
    if mode in ('Revised', 'Isolated'):
        assert name == 'Froberg.CharacteristicTwo'
        print(read('Sections'))
        print(read('Finite'))
        old = '  obtain ⟨B, modulo⟩ := A.exists_add_variable'
        assert body.count(old) == 1
        body = body.replace(old,
            '  let B := A.augmented\n'
            '  have modulo (j : Fin (n+1)) : B.seriesModulo j ≼ A.series := fun e =>\n'
            '    le_of_eq (congrArg (coeff e) (A.all_sections j))')
        start = body.index('  truncation_le_of_averaging (H :=')
        stop = body.index('end SquareZeroTuple', start)
        body = body[:start] + read('Apply') + '\n' + body[stop:]
    section(name, body)
if mode == 'Isolated':
    print(read('Isolated'))
elif len(sys.argv) == 4:
    assert sys.argv[3] == 'trace' and mode in ('Original', 'Revised')
    print(read('Trace'))
    if mode == 'Revised':
        for declaration in ('addPoint_mem', 'takeSection_spans', 'lift_mono', 'section_coefficients',
                            'SquareZeroTuple.all_sections', 'finite_moves', 'finite_error', 'finite_comparison'):
            print('#print axioms Froberg.' + declaration)
