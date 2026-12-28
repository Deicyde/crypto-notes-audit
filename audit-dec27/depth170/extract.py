from pathlib import Path
import sys
import subprocess as sp
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
prefix = 'notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/ProofSystem.lean'
text = sp.check_output(['git', '-C', sys.argv[1], 'show', pin+':'+prefix], text=True)
assert text.startswith('import Mathlib\n')
Path(sys.argv[2]).write_text(text.replace('import Mathlib\n', 'import Mathlib.Data.ZMod.Basic\nimport Mathlib.Basic.Real.Basic\n', 1))
