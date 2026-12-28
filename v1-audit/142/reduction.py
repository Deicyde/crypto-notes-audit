"""Replay the pinned group proof and the logical step of Corollary 1.2."""
from pathlib import Path
import subprocess
import sys

pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
src = Path(sys.argv[1]).resolve()
folder = 'notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/'
name = folder + 'Groups/Grushko.lean'
body = subprocess.check_output(['git', '-C', str(src), 'show', pin+':'+name])
if body != (src/name).read_bytes():
    raise ValueError("Local group lemma differs from pinned copy")
audit = (Path(__file__).resolve().parent / 'Separation.lean').read_bytes()
if not audit.startswith(b'import Mathlib\n'):
    raise ValueError("Unexpected audit imports")
joined = body + b'\n' + audit.split(b'\n', 1)[1]
lean = ['lean', '+leanprover/lean4:v4.34.1', '-j1', '-DautoImplicit=false',
        '-DrelaxedAutoImplicit=false', '-Dlinter.all=false', '-DwarningAsError=true', '--stdin']
sys.exit(subprocess.run(lean, input=joined).returncode)
