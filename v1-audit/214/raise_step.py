"""Exact arithmetic for Note 214. No external packages."""
from fractions import Fraction
from math import comb, prod


def determinant(rows):
    a = [row.copy() for row in rows]
    last = 1
    for i in range(len(a) - 1):
        pivot = a[i][i]
        assert pivot
        for k in range(i + 1, len(a)):
            for j in range(i + 1, len(a)):
                top = pivot * a[k][j] - a[k][i] * a[i][j]
                a[k][j], rem = divmod(top, last)
                assert rem == 0
        last = pivot
    return a[-1][-1]


def check(r):
    bits = range(r)
    masks = range(1 << r)
    q = [i % 3 + 1 for i in bits]
    p = [q[i] + (1 << i) for i in bits]
    # A is the coefficient matrix with central exponent sum equal to 1.
    a = [[0 for s in masks] for t in masks]
    for s in masks:
        a[s][s] = 1
        for i in bits:
            rate = -q[i] if s >> i & 1 else p[i]
            a[s][s] += rate
            a[s][s ^ (1 << i)] -= rate
    assert determinant(a) == prod(t + 1 for t in masks)
    # Check rows against the derivative in the direction killing the chosen factors.
    for x in [2, -7, 17]:
        y = [3 * i + 3 for i in bits]
        g = [Fraction(1, x * prod(y[i] + (x if s >> i & 1 else 0) for i in bits))
             for s in masks]
        for s in masks:
            derivative = Fraction(1, x)
            for i in bits:
                v = -((s >> i) & 1)
                derivative += Fraction(-q[i] * v, y[i]) + Fraction(p[i] * (1 + v), x + y[i])
            assert x * g[s] * derivative == sum(c * z for c, z in zip(a[s], g))
    # For each hyperplane specialization, build the actual residue vector.
    # Check it kills every row, including every choice of the two denominators per index.
    for t in masks:
        res = [prod(comb(p[i] - ((s >> i) & 1), q[i] - ((s >> i) & 1))
                    for i in bits if t >> i & 1) for s in masks]
        assert res[0] > 0
        for s in masks:
            assert sum(c * z for c, z in zip(a[s], res)) == (1 + t) * res[s]
    print('dimension', r + 1, 'determinant', determinant(a),
          'specializations', len(masks), 'residue equations', len(masks)**2)


for size in range(7):
    check(size)
