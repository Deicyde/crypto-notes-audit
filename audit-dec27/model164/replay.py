"""Replay the read simulation against the pinned layer/program definitions."""
from pathlib import Path
import hashlib, re, subprocess, sys, tempfile

root = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
src = 'notes/000164-branching-program-time-space/lean/'
def read(path):
    return subprocess.check_output(['git','-C',str(repo),'show',pin+':'+src+path], text=True)
tc = read('lean-toolchain').strip()
raw = read('BranchingTimeSpace/Definitions.lean').splitlines(keepends=True)
core = ''.join(raw[19:42])
if not core.startswith('variable {ι V : Type}') or not core.endswith('P.start)\n'):
    raise SystemExit('Unexpected program definitions')
body = (root / 'Clip.lean').read_text()
header = 'import Std\nnamespace BranchingTimeSpace\nnotation "ℕ" => Nat\nabbrev Bit := Bool\n'
combined = header + core + '\n' + body
if re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|set_option)\b', combined):
    raise SystemExit('Unsupported declaration or proof shortcut')
with tempfile.TemporaryDirectory() as tmp:
    f = Path(tmp) / 'Check.lean'
    f.write_text(combined)
    print('Pin',pin,tc)
    print('Definitions.lean lines 20–42 SHA-256',hashlib.sha256(core.encode()).hexdigest())
    p = subprocess.run(['lean','+'+tc,'-j1','-DautoImplicit=false','-DwarningAsError=true','Check.lean'],
                       cwd=tmp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(p.stdout,end='')
    p.check_returncode()
    names = ('unique', 'exact_result', 'costs', 'exact_pair', 'tableCosts', 'tableEval',
             'fallback_identity', 'product_identity', 'square', 'joint_tape', 'joint_square', 'fixed_eval')
    reports = len(names)
    lines = p.stdout.strip().splitlines()
    if len(lines) != reports or body.count('#print axioms ') != reports:
        raise SystemExit('Missing reports or unexpected diagnostics')
    for name, line in zip(names, lines):
        label = "'BranchingTimeSpace.Clip." + name + "'"
        if not line.startswith(label + ' '):
            raise SystemExit('Missing expected theorem ' + label)
        if line == label + ' does not depend on any axioms': continue
        m = re.fullmatch(r"'.+' depends on axioms: \[(.+)\]",line)
        if not m or set(m.group(1).split(', ')) - {'propext','Classical.choice','Quot.sound'}:
            raise SystemExit('Unexpected axiom or diagnostic')
    print('PASS',reports,'axiom reports')
