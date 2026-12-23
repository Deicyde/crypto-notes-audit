"""Build and check the length of note 160's specific four-column prefix."""
import subprocess, sys, tempfile
from pathlib import Path
here = Path(__file__).resolve().parent
src = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here.parent.parent / 'source'
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
sd = 'notes/000160-circuit-size-to-depth/lean/SizeDepth/LowerBound'
enc = 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Encoding.lean'
def get(f, a, b):
    src_text = subprocess.check_output(['git', '-C', str(src), 'show', f'{pin}:{f}'],text=True)
    return '\n'.join(src_text.splitlines()[a-1:b])
sections = {
    "TREE": get(enc,17,67), "CODE": get(enc,75,87), "INST": get(enc,98,100)+'\n'+get(enc,103,105),
    "BINARY": get(enc,132,134), "SPELL": get(sd+'/Quantifiers.lean',79,80),
    "KIND":get(sd+'/Instance.lean',55,55), "COLUMNS":get(sd+'/Instance.lean',59,63)
}
text = 'import Std\n'+(here/'Encoding.lean.in').read_text()+(here/'Floor.lean.in').read_text()
for tag, source in sections.items():
    marker = f'@@{tag}@@'
    if text.count(marker)!=1:
        raise ValueError(marker)
    text = text.replace(marker, source)
with tempfile.TemporaryDirectory(dir=here) as d:
    (Path(d)/'Floor.lean').write_text(text)
    subprocess.run(['lean','+leanprover/lean4:v4.34.1','-j1','-DautoImplicit=false', '-DwarningAsError=true','Floor.lean'],cwd=d,check=True)
