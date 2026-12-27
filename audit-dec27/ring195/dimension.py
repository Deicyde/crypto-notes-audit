"""Interpolation and the remaining constraint for the double ring in finding 55.

Use the 289 values on a 17 by 17 rectangle as free coordinates per copy.
The propagation argument is separate. No full 4096-sheet matrix is built.
"""
from fractions import Fraction


def mul(a, b):
    value = 0
    for _ in range(6):
        if b & 1:
            value ^= a
        a <<= 1
        if a & 64:
            a ^= 0b1000011  # X^6 + X + 1
        b >>= 1
    return value


F = range(64)
times = [[mul(a, b) for b in F] for a in F]
# The quotient is a commutative ring. A two-sided inverse for every
# nonzero element makes it a field.
inverse = {a: times[a].index(1) for a in F if a}
assert all(times[i][a] == 1 for a, i in inverse.items())
A = tuple(range(1, 33))
B = tuple(x for x in F if x not in A)
special = 33
H = tuple(x for x in B if x != special)[:17]
assert len(H) == 17 and special in B and special not in H


def product(values):
    v = 1
    for x in values:
        v = times[v][x]
    return v


def dot(u, v):
    total = 0
    for a, b in zip(u, v, strict=True):
        total ^= times[a][b]
    return total


def weights(points, x):
    return [product(times[x ^ y][inverse[z ^ y]] for y in points if y != z)
            for z in points]


def interpolation(points):
    table = [weights(points, x) for x in F]
    assert len(points) == 17 and len(set(points)) == 17
    for j, x in enumerate(points):
        assert table[x] == [int(i == j) for i in range(17)]
    for k in range(17):
        mono = [product([x] * k) for x in F]
        samples = [mono[x] for x in points]
        assert [dot(row, samples) for row in table] == mono
    return table


L = interpolation(H)
interpolation(A[:17])
# One polynomial table P(u,v) per copy. Its values on H x H recover
# its 289 coefficients in this basis. The only twist is at (33,33).
evaluation = [times[x][y] for x in L[special] for y in L[special]]
assert len(evaluation) == 289 and all(evaluation)
row = evaluation + evaluation  # subtraction equals addition in characteristic 2
assert dot(row, [1] * 289 + [0] * 289) == 1
# Solve for the first coordinate in terms of the other 577. Each vector
# has its own nonzero coordinate outside the pivot, proving independence.
for i in range(1, len(row)):
    v = [0] * len(row)
    v[i] = 1
    v[0] = times[inverse[row[0]]][row[i]]
    assert dot(row, v) == 0
dimension = len(row) - 1
print('All 63 nonzero elements invert in the selected field.')
print('Checked interpolation on both halves for every monomial of degree 0 through 16.')
print('Seed labels:', H)
print('Free coordinates before the twist:', len(row))
print('Remaining constraint rank: 1')
print('Independent vectors in its kernel:', dimension)
for n in (2, 3, 2048):
    print(f'n={n}, sheets={2*n}, dimension per sheet={Fraction(dimension,2*n)}')
