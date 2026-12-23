"""Use just the pinned interpreter and the Lean toolchain, no Mathlib build."""
from pathlib import Path
import subprocess,sys,tempfile
here = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
def read(path):
    return subprocess.check_output(['git','-C',str(repo),'show',pin+':notes/'+path],text=True)
wordram = read('000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean')
tc = read('000164-branching-program-time-space/lean/lean-toolchain').strip()
lean=['lean','+'+tc,'-j1','-DautoImplicit=false']
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/'Check.lean'
    src=(here/'Stream.lean').read_text()
    assert src.startswith('import Shared.Complexity.Definitions.WordRAM\nimport Std\n')
    f.write_text('import Std\n'+wordram+'\n'+src.split('\n',2)[2])
    print('Interpreter pin',pin,flush=True)
    res=subprocess.run(lean+[str(f)],text=True,stdout=subprocess.PIPE)
    print(res.stdout.replace(str(f),'Check.lean'),end='')
    res.check_returncode()
    assert 'sorryAx' not in res.stdout
