"""Count the constant-free representatives in the note 207 finite checks."""
from pathlib import Path
from itertools import product
from math import comb
import sys


if not __debug__:
    raise SystemExit('Leave Python assertions enabled.')
root = Path(sys.argv[1]).resolve() / 'notes/000207-mod-three-correlation-bound'
source = (root/'code/check.py').read_text()
for fragment in ['linear = (-1.0) ** weight[points[:, None] & points]',
                 'higher = np.ones((1, 2**n), dtype=np.int8)',
                 'for size in range(2, d + 1):',
                 'for s in subsets(n, size):',
                 'higher = np.vstack([higher, higher *',
                 '((6, 1, 2), (6, 2, 4), (5, 3, 4))']:
    assert fragment in source, fragment
assert 'P.FactorsThrough fun x => weight x % D' in (root/'lean/ModThree/Definitions.lean').read_text()
assert 'CountsModulo D P → HasCubeDegreeLE P (D - 1)' in (root/'lean/ModThree/Statements.lean').read_text()

# Three-bit inputs, four distinct residues. A function of the residue is
# specified by four output bits. Try all sixteen choices and all decoders.
inputs = list(product((0, 1), repeat=3))
one_bit = list(product((0, 1), repeat=4))
decoders = list(product(range(4), repeat=2))
assert not any(all(g[f[sum(x) % 4]] == sum(x) % 4 for x in inputs) for f in one_bit for g in decoders)
print('Residue mod 4 on three bits: no one-bit recovery in',len(one_bit)*len(decoders),'map/decoder pairs.')
for x, y, z in inputs:
    r = (x+y+z) % 4
    lo, hi = x^y^z, (x&y)^(x&z)^(y&z)
    assert lo + 2*hi == r
print('Two polynomials recover the residue on every one of the eight inputs.')

# Count binary polynomial functions in the unique multilinear representation.
# The constant term flips every sign, leaving the magnitude of the mean fixed.
print('n  d  linear_columns  higher_rows  representatives  all_functions')
for n,d in [(6,1),(6,2),(5,3)]:
    columns = 2**n
    rows = 2**sum(comb(n,k) for k in range(2,d+1))
    all_functions = 2**sum(comb(n,k) for k in range(d+1))
    assert columns*rows*2 == all_functions
    print(n,d,columns,rows,columns*rows,all_functions)
print('The omitted constant term preserves the absolute correlation, so the maximum is unchanged.')
