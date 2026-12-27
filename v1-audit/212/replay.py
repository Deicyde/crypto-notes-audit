"""Check the pinned source bodies and the audit in one Lean invocation."""
from pathlib import Path
import os, subprocess, sys

root=Path(sys.argv[1]).resolve()
base=root/'notes/000212-weak-froberg-conjecture/lean'
here=Path(__file__).resolve().parent
pin='a9d52cd52f439085d5bcb306a8c318cd258878e9'
seen=set()
chunks=['import Mathlib']
def append(body):
    lines=body.splitlines()
    for line in lines:
        if line.startswith('import '):
            visit(line.split()[1])
    extra=['end'] if 'noncomputable section' in lines else []
    chunks.extend(['section']+[line for line in lines if not line.startswith('import ')]+extra+['end'])

def visit(name):
    if name in seen or name=='Mathlib':
        return
    if not name.startswith(('Shared.', 'Froberg.')):
        raise ValueError(name)
    libs=root/'notes/000017-index-of-encryption-and-complexity-notes/lean/shared'
    source=libs if name.startswith('Shared.') else base
    file=(source/(name.replace('.','/')+'.lean')).relative_to(root)
    src=subprocess.check_output(['git','show',pin+':'+file.as_posix()],cwd=root).decode()
    append(src)
    seen.add(name)
    print(name,flush=True)

append((here/'Uniform.lean').read_text())
if len(seen)!=18:
    raise RuntimeError("Unexpected module count")
lean=['lean','+leanprover/lean4:v4.34.1','-j1','-DautoImplicit=false',
      '-DrelaxedAutoImplicit=false','-Dlinter.all=false','--stdin']
sys.exit(subprocess.run(lean,cwd=here,input='\n'.join(chunks)+'\n',text=True).returncode)
