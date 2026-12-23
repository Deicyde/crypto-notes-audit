"""Note 196. Exact finite calculations on permutations, with no external packages."""
from fractions import Fraction
from itertools import permutations
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('Leave Python assertions enabled.')

note = Path(sys.argv[1]) / 'notes/000196-symmetric-group-diameter'
lean = note / 'lean/GroupDiameter'
assert 'the eigenvalue, between 0 and 1' in (note/'README.md').read_text()
assert '∑ x : Tuple n t, ∑ y : Tuple n t, (μ.pr fun g => g • x = y) ^ 2' in (lean/'Definitions.lean').read_text()
assert 'collisions_le : collisions t μ ≤ 2' in (lean/'Definitions.lean').read_text()
assert 'Law G := μ.map (·⁻¹) * μ' in (lean/'Fourier.lean').read_text()
assert 'collisions ℓ μ = fixedTuples ℓ (symmetrize μ)' in (lean/'Tuples.lean').read_text()
assert 'collisions ℓ (μ₁ * μ₂) ≤ fixedTuples ℓ (symmetrize μ ^ 2)' in (lean/'Tuples.lean').read_text()

def compose(g, h):
    return tuple(g[x] for x in h)

def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))

def check_group(moves):
    identity = tuple(range(len(moves[0])))
    assert identity in moves
    assert all(tuple(sorted(g)) == identity for g in moves)
    generated = {identity}
    pending = [identity]
    while pending:
        g = pending.pop()
        for h in moves:
            product = compose(g, h)
            if product not in generated:
                generated.add(product)
                pending.append(product)
    assert generated == set(permutations(identity))
    return len(generated)

def matrix(moves):
    points = range(len(moves[0]))
    return [[Fraction(sum(g[i] == j for g in moves), len(moves)) for j in points] for i in points]

def collisions(moves):
    return sum(v*v for row in matrix(moves) for v in row)

def expected_fixed(moves):
    return Fraction(sum(sum(g[i] == i for i in range(len(g))) for g in moves), len(moves))

def symmetrize(moves):
    return [compose(inverse(g), h) for g in moves for h in moves]

def twice(moves):
    return [compose(g, h) for g in moves for h in moves]

identity = (0, 1, 2, 3, 4)
cycle = (1, 2, 3, 4, 0)
common = [identity, cycle, inverse(cycle), (0, 1, 2, 4, 3)]
for label, last, score, form in [('A', (0, 2, 1, 4, 3), 51, -4), ('B', (0, 3, 4, 1, 2), 39, -2)]:
    moves = common + [last]
    assert len(set(moves)) == 5 and set(map(inverse, moves)) == set(moves)
    size = check_group(moves)
    m = matrix(moves)
    assert m == list(map(list, zip(*m)))
    diagonal = [m[i][i] for i in range(5)]
    assert diagonal == [Fraction(a, 5) for a in (3, 2, 2, 1, 1)]
    assert sum(diagonal) == expected_fixed(moves) == Fraction(9, 5)
    v = (0, 0, 0, 1, -1)
    quad = sum(v[i]*m[i][j]*v[j] for i in range(5) for j in range(5))
    assert quad == Fraction(form, 5) < 0
    a = collisions(moves)
    assert a == expected_fixed(symmetrize(moves)) == Fraction(score, 25)
    assert (a <= 2) == (label == 'B')
    print(f'{label}: group size {size}, transition counts out of 5')
    for row in m:
        print(*(int(5*x) for x in row))
    print('Expected fixed points', expected_fixed(moves), 'quadratic form', quad)
    print('Symmetrized expected fixed points', a, 'mixes one point', a <= 2)

# A separate, non-reversible walk gives strict inequality in the doubling bound.
moves = [(0, 1, 2), (1, 2, 0), (1, 0, 2)]
assert check_group(moves) == 6
actual = collisions(twice(moves))
upper = expected_fixed(twice(symmetrize(moves)))
assert actual == Fraction(85, 81) < Fraction(97, 81) == upper
print('Three-point walk: doubled collision score', actual, 'upper bound', upper)
