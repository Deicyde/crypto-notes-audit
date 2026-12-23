"""Regenerate the standalone proof-output check with the pinned source declarations."""
from pathlib import Path
from subprocess import check_output
import sys
p = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else (p/'../../source').resolve()
rev = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
shared = 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/'
def source(f, i, j):
    lines = check_output(['git', '-C', str(root), 'show', f'{rev}:{shared}{f}.lean'],text=True).splitlines()
    return '\n'.join(lines[i-1:j])+'\n'
decls = [('CNF','ProofSystems/CNF',1,32), ('DERIV','ProofSystems/Derivation',1,22),
         ('RES','ProofSystems/ParityResolution',3,40),
         ('MACHINE','Complexity/Definitions/TuringMachine',1,81),
         ('TREE','Complexity/Definitions/Encoding',17,36)]
s = (p/'ProofOutput174.lean.in').read_text()
for token, path, first,last in decls:
    assert s.count('-- SOURCE '+token) == 1
    s=s.replace('-- SOURCE '+token,source(path,first,last))
enc=source('Complexity/Definitions/Encoding',95,145)
for fragment in ['.ofList (List.replicate n .nil)', '(List.range (n.val.log2 + 1)).map n.val.testBit',
                 '.ofList (l.map enc)', '.node (enc p.1) (enc p.2)', '⟨Tree.ofBool, Tree.ofBool_injective⟩']:
    assert fragment in enc, fragment
(p/'ProofOutput174.lean').write_text(s)
print(f'Extracted {len(decls)} source blocks and checked five encoding conventions at {rev}.')
