"""Replay Label.lean with one Mathlib load. Python 3.10+, built pinned Mathlib."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
mlib = Path(sys.argv[2]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
if subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip() != pin:
    raise SystemExit('Unexpected upstream revision')
notes = repo / 'notes'
shared = notes / '000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity'
base = notes / '000192-word-equations-length-undecidable/lean'
toolchain = (base/'lean-toolchain').read_text().strip()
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
def body(path):
    if path.is_relative_to(repo):
        rel = path.relative_to(repo).as_posix()
        data = subprocess.check_output(['git', '-C', str(repo), 'show', pin+':'+rel])
        if data != path.read_bytes():
            raise SystemExit('Modified input: '+rel)
    return re.sub(r'^import [a-zA-Z0-9_.]+\s*$', '', path.read_text(), flags=re.M)

# Only the first few sorting lemmas of Coded.lean are used. Their full proofs
# are included. Explicitly close scopes otherwise closed by the module boundary.
parts = ['import Mathlib', body(shared/'Definitions/Encoding.lean'), 'end']
coded = body(shared/'PolyTime/Calculus/Coded.lean')
parts.extend([coded.split('/-- The codes increase along the sorted list.')[0],
              'end Instances\nend Complexity\nend'])
for name in ['Definitions','Background/AffineForms','Background/Substitution','Gadgets','Reduction']:
    parts.append(body(base/'WordEquations'/f'{name}.lean'))
parts.append(body(here/'Label.lean'))
with tempfile.TemporaryDirectory() as folder:
    source = Path(folder)/'Combined.lean'
    source.write_text('\n\n'.join(parts))
    print('Checked declarations are from Note 192 plus the audit file Label.lean.',flush=True)
    subprocess.run(lean+[str(source)],cwd=here,env=env,check=True)
