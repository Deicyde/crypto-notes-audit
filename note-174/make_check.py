"""Build the standalone arithmetic harness from the pinned CNF and depth definitions."""
from pathlib import Path
from subprocess import check_output
import sys
p = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else (p/'../../source').resolve()
rev = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
shared = 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/'
note = 'notes/000174-random-3cnf-hard-for-res-parity/lean/DenseCNF/'
def part(f, first, last):
    lines = check_output(['git', '-C', str(root), 'show', f'{rev}:{f}'],text=True).splitlines()
    return '\n'.join(lines[first-1:last])+'\n'
cnf = part(shared+'ProofSystems/CNF.lean', 1, 32)
tree = part(shared+'Complexity/Definitions/Encoding.lean', 17, 36)
depth = part(note+'ProofSearch/Reduction.lean', 55, 55)
# The standalone proof takes the two upstream displayed estimates as premises.
# Fail if either the displayed estimate or the final use has changed.
checks = [
    ('ProofSearch/Reduction.lean',65,66,'4 * n ^ 3 ≤ 2 ^ addressLength n'),
    ('ProofSearch/Formula.lean',119,120,'(formula F).size = 64 * (n * 2 ^ ℓ) ^ 2 * (ℓ + 6) +'),
    ('ProofSearch/Renaming.lean',15,15,'(rename f Φ).size = Φ.size'),
    ('ProofSearch/Reduction.lean',72,73,'rename number (formula (table (depth n₀ F) (addressLength (depth n₀ F)) F))'),
    ('ProofSearch.lean',23,26,'⟨reduce n₀, 112, polyTime_reduce n₀'),
]
for filename,i,j,expected in checks:
    assert expected in part(note+filename,i,j)
assert '(List.range (n.val.log2 + 1)).map n.val.testBit' in part(shared+'Complexity/Definitions/Encoding.lean',137,137)
text = (p/'ProofSearch174.lean.in').read_text().replace('-- SOURCE CNF',cnf).replace('-- SOURCE DEPTH',depth).replace('-- SOURCE TREE',tree)
(p/'ProofSearch174.lean').write_text(text)
print(f'Extracted CNF, depth, tree data and checked {len(checks)} source anchors from {rev}.')
