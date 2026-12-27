"""Finite arithmetic checks for the changes of attaching map in Covers.md."""
from math import lcm, isqrt


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def det(matrix):
    # Fraction-free elimination. The strict diagonal dominance avoids zero pivots.
    a = [list(row) for row in matrix]
    last = 1
    for j in range(len(a) - 1):
        pivot = a[j][j]
        assert pivot
        for i in range(j + 1, len(a)):
            for k in range(j + 1, len(a)):
                x = pivot*a[i][k] - a[i][j]*a[j][k]
                q, remainder = divmod(x, last)
                assert remainder == 0
                a[i][k] = q
        last = pivot
    return a[-1][-1]


def test(r, p):
    assert prime(r) and prime(p) and pow(2, r, p) == 1
    m = lcm(*range(1, r))
    h = lcm(*range(1, p))
    a = h * pow(h, -1, p)
    scalar = pow(2, pow(m, -1, r), p)
    assert all(a % size == 0 for size in range(1, p))
    assert all(m % size == 0 for size in range(1, r))
    assert pow(scalar, m, p) == 2
    assert (1 + a - a*pow(scalar, m, p)) % p == 0
    # Direct matrices for all possible cycle lengths, including the first failure.
    for size in range(1, r+1):
        matrix = [[(1+a)*(i == j) - a*(i == (j+m) % size)
                   for j in range(size)] for i in range(size)]
        if size < r:
            assert all(x == (i == j) for i, row in enumerate(matrix)
                       for j, x in enumerate(row))
        else:
            d = det(matrix)
            assert d == (1+a)**r - a**r and d > 1 and d % p == 0
            # Exhibit a left null vector over the same field as the coefficient test.
            assert all(sum(pow(scalar, i, p)*matrix[i][j] for i in range(r)) % p == 0
                       for j in range(r))
    print(f"first cover {r}, first module {p}, exponent {m}, scalar {scalar}, "
          f"determinant has {len(str(d))} digits and vanishes mod {p}")


for pair in ((2, 3), (3, 7), (5, 31), (7, 127), (11, 23)):
    test(*pair)
