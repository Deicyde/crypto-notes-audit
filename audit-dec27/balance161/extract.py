"""Load the sum and depth definitions from the pinned Git snapshot."""
from pathlib import Path
import subprocess, sys, hashlib
revision = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
repo = sys.argv[1]
paths = subprocess.check_output(['git', '-C', repo, 'ls-tree', '-r', '--name-only', revision, 'notes/'], text=True)
paths = [x for x in paths.splitlines() if x.startswith('notes/000161-') and x.endswith('/lean/SumsOfProducts/Definitions.lean')]
assert len(paths) == 1
source = subprocess.check_output(['git','-C',repo,'show', revision+':'+paths[0]], text=True)
lines = source.splitlines(keepends=True)
assert lines[0] == 'import Mathlib\n' and 'φ.eval = f' in lines[60]
text = """import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Function.DependsOn
import Mathlib.Analysis.SpecialFunctions.Pow.Real

""" + ''.join(lines[2:61]) + '\nend SumsOfProducts\n'
Path('Concepts.lean').write_text(text)
print(paths[0], 'lines 3–61 with narrower imports', hashlib.sha256(text.encode()).hexdigest())
