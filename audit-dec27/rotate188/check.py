"""Exact small instances, separate from the asymptotic estimates."""
from fractions import Fraction as F
from itertools import product
from math import prod

assert __debug__


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def times(matrix, v):
    return tuple(dot(row, v) for row in matrix)


def basis(n, i):
    return tuple(int(i == j) for j in range(n))


def reflection(r):
    # Rational strengths lambda, B and Lambda along a Pythagorean cone.
    t = F(1, r+1)
    spike, extra, original = 2*t, 1-r*t*t, 1+r*t*t
    w = [spike/original]*r + [extra/original]
    v = [int(i == 0)-a for i, a in enumerate(w)]
    assert dot(w, w) == 1
    H = [[int(i == j)-x*y/(1-w[0]) for j, y in enumerate(v)]
         for i, x in enumerate(v)]
    assert times(H, basis(r+1, 0)) == tuple(w)
    for i in range(r+1):
        for j in range(r+1):
            assert dot(H[i], H[j]) == int(i == j)


def rank_test(P, x, v, B, d):
    # Contract every ordered entry, without normalizing v.
    n = len(x)
    m = []
    for i in range(n):
        row = []
        for j in range(n):
            val = sum(B*x[i]*x[j]*prod(x[a]*v[a] for a in ix)
                      for ix in product(range(n), repeat=P-2))
            assert val == B*x[i]*x[j]*dot(x, v)**(P-2)
            # A deterministic symmetric perturbation with spectral norm at most 1.
            row.append(val + int(i == j)*(-1)**j)
        m.append(row)
    best = F(0)
    for i in range(n):
        z = basis(n, i)
        for _ in range(d):
            if dot(z, z) == 0:
                break
            y = times(m, z)
            score = F(dot(y, y), dot(z, z) * dot(v, v)**(P-2))
            if score > best:
                winner = y
                best = score
            z = y
    assert best > 21**2
    assert 100*dot(winner, x)**2 >= 81*dot(winner, winner)


for r in range(1, 25):
    reflection(r)
print("orthogonal splitting and first columns:", 24)
count = 0
for x in [(F(3, 5), F(4, 5)), (F(1, 3), F(2, 3), F(2, 3))]:
    assert dot(x, x) == 1
    for j in range(len(x)):
        for sign, order in product((-1, 1), range(3, 8)):
            v = tuple(2*sign*bit for bit in basis(len(x), j))
            rank_test(order, x, v, 1_000_000, 4)
            count += 1
print("ordered tensor contractions and power-column choices:", count)
count = 0
for w, d in product(range(6), repeat=2):
    for a in range(4096):
        lo = (a >> d) % (1 << (2*w))
        high = a % (1 << (2*(w+d)))
        assert lo == (high >> d) % (1 << (2*w))
        count += 1
print("digit windows, including zero width and overflow:", count)
