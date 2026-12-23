"""Check the RAM example with unmodified declarations from the pinned Git objects."""
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
if len(sys.argv) > 3:
    raise SystemExit("Usage: python3 ram.py [checkout [assembled.lean]]")
src = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else here.parent.parent / 'source'
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
note = 'notes/000160-circuit-size-to-depth/lean/SizeDepth'
sd = note+'/Definitions.lean'
lib = 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared'
shared = lib+'/Complexity/Definitions'
enc = shared+'/Encoding.lean'

def get(f, a=1, b=None):
    source = subprocess.check_output(['git', '-C', str(src), 'show', f'{pin}:{f}'], text=True)
    return '\n'.join(source.splitlines()[a-1:b])

def template(name):
    return (here / (name + '.lean.in')).read_text()

text = '\n'.join(['import Std', get(shared+'/TuringMachine.lean'), template('Number'),
                  template('Encoding'), get(lib+'/ProofSystems/CNF.lean'), template('Ram')])
clock = get(note+'/RAM/Textbook.lean',57,57)
growth = get(note+'/RAM/Textbook.lean',60,60)
width = clock.split('ConstructibleIn ',1)[1].split(' fun n => n :=',1)[0]
if clock != f'theorem constructible_logarithm (b : ℕ) : ConstructibleIn {width} fun n => n :=' or \
        growth != f'theorem exponentAtMost_logarithm (b : ℕ) : ExponentAtMost {width} 0 := by':
    raise ValueError('Unexpected guard theorem statements')
sections = {
    'TREE': get(enc,17,67),
    'CODE': get(enc,75,87),
    'INST': get(enc,98,100)+'\n'+get(enc,103,111),
    'BINARY': get(enc,89,91)+'\n'+get(enc,121,122)+'\n'+get(enc,131,147),
    'COMPUTES': get(shared+'/PolyTime.lean',17,21),
    'FORMULAS': template('Formulas'),
    'QBF': get(sd,85,106),
    'ALTERNATING': get(sd,23,81),
    'NUMBERING': template('Alternating'),
    'LANG': get(shared+'/Classes.lean',15,15),
    'DTIME': get(shared+'/Classes.lean',29,32),
    'CONSTRUCT': get(sd,17,19),
    'RAM': get(sd,110,138),
    'RUN': get(sd,139,158),
    'WIDTH': width
}
for tag, source in sections.items():
    marker = f'@@{tag}@@'
    if text.count(marker) != 1:
        raise ValueError(marker)
    text = text.replace(marker, source)
text += '\n'+template('Uniform')+'\n'+template('Relaxed')
if len(sys.argv) > 2:
    Path(sys.argv[2]).write_text(text)
with tempfile.TemporaryDirectory(dir=here) as d:
    (Path(d)/'Ram.lean').write_text(text)
    subprocess.run(['lean', '+leanprover/lean4:v4.34.1', '-j1', '-DautoImplicit=false', '-DwarningAsError=true', 'Ram.lean'], cwd=d,check=True)
