"""Attach the audit compiler to the source Bit, Layer, run, Program and eval."""
from pathlib import Path
from subprocess import check_output
from sys import argv
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
p = 'notes/000164-branching-program-time-space/lean/BranchingTimeSpace/Definitions.lean'
lines = check_output(['git','-C',argv[1],'show',pin+':'+p],text=True).splitlines()
print('''import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
namespace BranchingTimeSpace''')
assert lines[15].startswith('abbrev Bit') and lines[41].endswith('P.start)')
print('\n'.join(lines[15:42]))
print(Path(__file__).with_name('Phase.lean').read_text())
