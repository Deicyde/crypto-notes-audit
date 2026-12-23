"""Replay the finite-domain induction with the smaller height. Python 3.10+."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo, mlib = (Path(s).resolve() for s in sys.argv[1:3])
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
if subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip() != pin:
    raise SystemExit('Unexpected upstream revision')
base = 'notes/000141-simple-tractable-csp-algorithm/lean/'
def upstream(name):
    return subprocess.check_output(['git', '-C', str(repo), 'show', pin + ':' + base + name], text=True)

toolchain = upstream('lean-toolchain').strip()
assert (mlib/'lean-toolchain').read_text().strip() == toolchain
lean = ['lean','+'+toolchain,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-Dlinter.all=false']
paths = [mlib / '.lake/build/lib/lean', *sorted(mlib.glob('.lake/packages/*/.lake/build/lib/lean'))]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)))
# Check the pinned Mathlib.lean and all modules under Mathlib/.
sources = [mlib/'Mathlib.lean', *(mlib/'Mathlib').rglob('*.lean')]
files = {f.relative_to(mlib).as_posix(): hashlib.sha256(f.read_bytes()).hexdigest() for f in sources}
digest = hashlib.sha256(''.join(files[i]+'  '+i+'\n' for i in sorted(files)).encode()).hexdigest()
if digest != '7e06d0ca4eb1094497ff49241f1892fe7966d31f584dc12838d5c9e47c49394e':
    raise SystemExit('Expected Mathlib source at d13f23b723b8a846827a245b89c10fc7d3f11612')

seen = {'Mathlib'}
parts = ['import Mathlib']
imports = re.compile(r'^import (\S+)\s*$', re.M)

def add(name):
    if name in seen:
        return
    seen.add(name)
    assert name.startswith('TractableCSP.')
    body = upstream(name.replace('.', '/')+'.lean')
    for dep in imports.findall(body):
        add(dep)
    # Close the outer noncomputable section normally closed by end-of-file.
    parts.append(imports.sub('', body))
    if re.search('^noncomputable section$', body, re.M):
        parts.append('end')

add('TractableCSP.Induction')
parts.append(imports.sub('', (here/'Levels.lean').read_text()))
ind = imports.sub('', upstream('TractableCSP/Induction.lean'))
for old,new in [
    ('namespace TractableCSP\n', 'namespace TractableCSP.Audit\n'),
    ('end TractableCSP\n', 'end TractableCSP.Audit\nend\n'),
    ('height_lt largest', 'height_lt (counter.taylor top) largest'),
    ('height_lt_listLength (Nat.zero_lt_of_lt family.stable.two_le)', 'height_lt_listLength')]:
    assert ind.count(old)==1
    ind = ind.replace(old,new)
parts.extend([ind,'#check TractableCSP.Audit.multisorted_theorem',
              '#print axioms TractableCSP.Audit.multisorted_theorem'])
parts.append((here/'Paper.lean').read_text())
with tempfile.TemporaryDirectory() as folder:
    source = Path(folder)/'Combined.lean'
    source.write_text('\n\n'.join(parts))
    print(f'Note 141 at {pin}, {len(seen)-1} source modules plus the revised induction.',flush=True)
    result = subprocess.run(lean+[str(source)],cwd=here,env=env,text=True,stdout=subprocess.PIPE)
    print(result.stdout,end='')
    result.check_returncode()
    for theorem in ('multisorted_theorem','paper_multisorted'):
        assert f"'TractableCSP.Audit.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" in result.stdout
    assert 'sorryAx' not in result.stdout
