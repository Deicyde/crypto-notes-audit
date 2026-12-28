"""Rebuild the paper-to-library interpreter from the pin without the separation proof."""
from pathlib import Path
import subprocess,sys
pin='a9d52cd52f439085d5bcb306a8c318cd258878e9'
path='notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/InMemory/OnLibrary.lean'
src=Path(sys.argv[1]).resolve()
assert subprocess.check_output(['git','-C',src,'rev-parse','HEAD'],text=True).strip()==pin
s=subprocess.check_output(['git','-C',src,'show',pin+':'+path],text=True).splitlines()
assert s[:2]==['import RamLinearTime.Definitions.InMemory','import RamLinearTime.Separation']
assert s[181]=='open OnLibrary' and s[186].startswith('theorem Decides.library')
assert s[216].startswith('theorem log2_add_one_le')
# The strict linter reports one redundant simplification rule in step_view.
assert 'simp [view, Instr.exec, lt, show α ≠' in s[114]
s[114]=s[114].replace('simp [view, Instr.exec, lt, show α ≠', 'simp [view, lt, show α ≠')
print('import Strict')
print('\n'.join(s[2:182]))
print('\n'.join(s[216:220]))
print(Path(__file__).with_name('Interpreter.lean').read_text().rstrip())
