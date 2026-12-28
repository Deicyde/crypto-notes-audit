"""Build a combined Lean file from the pinned interpreter, program declarations and check."""
from pathlib import Path
import subprocess, sys, tempfile, re
base=Path(__file__).resolve().parent
pin='a9d52cd52f439085d5bcb306a8c318cd258878e9'
def src(p):
    return subprocess.check_output(['git','-C',sys.argv[1],'show',pin+':notes/'+p],text=True)
ram=src('000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean')
folder='000164-branching-program-time-space/lean/'
defs=''.join(src(folder+'BranchingTimeSpace/Definitions.lean').splitlines(True)[19:42])
tc=src(folder+'lean-toolchain').strip()
body=(base/'Reads.lean').read_text()
joined='import Init\n'+ram+'\nnamespace BranchingTimeSpace\nnotation "ℕ" => Nat\nabbrev Bit := Bool\n'+defs+'\n'+body
if re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide|set_option)\b',joined):
    raise SystemExit('Unexpected declaration')
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/'Check.lean'
    path.write_text(joined)
    result=subprocess.run(['lean','+'+tc,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                           '-DwarningAsError=true','Check.lean'],cwd=tmp,capture_output=True,text=True)
    print(result.stdout,end='')
    print(result.stderr,end='',file=sys.stderr)
    result.check_returncode()
    if 'sorryAx' in result.stdout or result.stdout.count('axioms')!=body.count('#print axioms'):
        raise SystemExit('Check reports')
