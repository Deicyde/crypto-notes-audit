"""Check the four-point example by matrix multiplication with integer counts.
The inputs are permutations of four labels, with no sampling or floating point.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('Enable assertions.')
base = Path(sys.argv[1]) / 'notes/000196-symmetric-group-diameter'
proof = base / 'lean/GroupDiameter'
assert 'The sum of the squared eigenvalues is at most a mean square' in (base / 'README.md').read_text()
assert 'theorem fixedTuples_sq_le_ex_twistedTrace_sq (hν : PositiveDefinite ν)' in (proof / 'TwistedTraces.lean').read_text()
assert 'positiveDefinite_symmetrize μ' in (proof / 'Doubling.lean').read_text()
assert 'μ.map (·⁻¹) * μ' in (proof / 'Fourier.lean').read_text()

tuples = list(permutations(range(4)))
identity = tuples[0]
def compose(g, h):
    return tuple(g[i] for i in h)
def inverse(g):
    return tuple(g.index(i) for i in range(4))
def swap(x):
    return (x[1], x[0], x[2], x[3])

# On four points, the permutations moving exactly two points are the six swaps.
moves = [g for g in tuples if sum(i != j for i, j in enumerate(g)) != 2]
assert len(tuples) == 24 and len(moves) == 18 and identity in moves
assert {inverse(g) for g in moves} == set(moves)
pairs = [compose(inverse(g), h) for g in moves for h in moves]
assert set(pairs) == set(tuples)  # all 24 permutations are reachable

# The ordinary matrix has a negative eigenvalue even though moves come
# with their inverses. Compare first-coordinate 0 with first-coordinate 1.
def value(x):
    return int(x[0] == 0) - int(x[0] == 1)
assert any(value(x) != 0 for x in tuples)
assert all(sum(value(compose(g, x)) for g in moves) == -2 * value(x) for x in tuples)
print('Ordinary walk eigenvalue', Fraction(-2, len(moves)))

def inspect(walk):
    rows = {x: Counter(compose(g, x) for g in walk) for x in tuples}
    size = len(walk)
    assert all(rows[x][y] == rows[y][x] for x in tuples for y in tuples)
    same = Fraction(sum(rows[x][x] for x in tuples), size)
    permuted = Fraction(sum(rows[x][swap(x)] for x in tuples), size)
    two = Fraction(sum(rows[x][y] * rows[y][x] for x in tuples for y in tuples), size**2)
    bound = (same**2 + permuted**2) / 2
    print('draws', size, 'fixed', same, 'swapped', permuted,
          'two-step trace', two, 'mean square', bound, 'bound holds', two <= bound)
    return same, permuted, two, bound

print('One draw, uniform on the 18 allowed moves')
assert inspect(moves) == (Fraction(4, 3), 0, Fraction(4, 3), Fraction(8, 9))
print('Two independent draws combined as in the paper')
assert inspect(pairs) == (Fraction(4, 3), Fraction(8, 9), Fraction(740, 729), Fraction(104, 81))
