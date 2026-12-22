"""Check control coverage using the original x86 parser and the targeted Lean build.
Usage: python3 control_parser.py PATH_TO_NOTE_15 PATH_TO_LEAN_COMPARATOR
"""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

note, build = (Path(a).resolve() for a in sys.argv[1:3])
x86 = note / 'test/x86'
control = subprocess.check_output([sys.executable, x86/'mutate.py', x86/'used.txt'], text=True)
original = (x86/'used.txt').read_text().splitlines()
pairs = list(zip(original, control.splitlines()))
assert len(original) == len(control.splitlines()) == 1907
with tempfile.TemporaryDirectory() as d:
    forms = Path(d) / 'mutated.txt'
    forms.write_text(control)
    proc = subprocess.run(['lean', '-j1', '--run', note/'lean/tools/Difftest.lean', forms],
                          env=dict(os.environ, LEAN_PATH=str(build/'.lake/build/lib/lean')),
                          cwd=build, text=True, input='', capture_output=True, check=True)
answers = proc.stdout.splitlines()
rejected = [s.split(': ',1)[0].removeprefix('NOT MODELLED ') for s in answers if s.startswith('NOT MODELLED ')]
assert len(rejected) == len(set(rejected)) == 76
unchanged = [s for s,t in pairs if s == t]
assert len(unchanged) == 110 and set(unchanged).isdisjoint(rejected)
assert sum(t in rejected for s,t in pairs) == len(rejected)
changed_modeled = sum(s != t and t not in rejected for s,t in pairs)
assert changed_modeled == 1721
print('Original x86 parser on the control list, with no processor records:')
print(answers[-1])
print('Unchanged:', len(unchanged))
print('Rejected:',len(rejected))
print('Changed and modeled:',changed_modeled)
for i,(s,t) in enumerate(pairs,1):
    if t in rejected:
        print(f'First rejection at used.txt line {i}: {s} -> {t}')
        break
