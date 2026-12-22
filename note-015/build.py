"""Compile the Lean comparison tools and their imports in an isolated directory."""
import sys, os, subprocess, re, shutil
from pathlib import Path
note = Path(sys.argv[1]).resolve()
src = note/'lean'
root = Path('lean-comparator').resolve()
if root.exists(): sys.exit('Run in a folder without a lean-comparator subdirectory.')
root.mkdir()
(root/'tools').mkdir()
for wrapper in ['Difftest64.lean','Difftest.lean','Agree.lean']:
    shutil.copyfile(src/'tools'/wrapper,root/'tools'/wrapper)
shutil.copyfile(src/'lean-toolchain',root/'lean-toolchain')
out = root/'.lake/build/lib/lean'
out.mkdir(parents=True)
env = dict(os.environ, LEAN_PATH=str(out))
done = set()
def build(name):
    if name in done: return
    done.add(name)
    path = Path(name.replace('.','/')+'.lean')
    for dep in re.findall(r'^import (Isa\.[.\w]+)', (src/path).read_text(), re.M):
        build(dep)
    (root/path).parent.mkdir(parents=True, exist_ok=True)
    (out/path).parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src/path,root/path)
    print(name, flush=True)
    subprocess.run(['lean','-j1','-DautoImplicit=false','-Dlinter.all=false','-DElab.async=false','-DmaxHeartbeats=4000000','-o',str(out/path.with_suffix('.olean')),str(path)],cwd=root,env=env,check=True)
subprocess.run(['lean','--version'],cwd=root,check=True)
build('Isa.A64.DiffTest')
build('Isa.Fetch')
build('Isa.Text')
print(f'Built {len(done)} Lean modules. All sources copied without edits.')
