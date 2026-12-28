"""An independent computation in Z[x,y,z] for the three degree-four maps."""
from fractions import Fraction
from itertools import product
from math import lcm


# A sparse polynomial matrix maps (output index, input index, exponent) to Z.
def mul(a, b):
    result = {}
    for (i, j, u), x in a.items():
        for (k, t, v), y in b.items():
            if j == k:
                key = i, t, tuple(r + s for r, s in zip(u, v))
                result[key] = result.get(key, 0) + x * y
    return {k: v for k, v in result.items() if v}


def cube(a):
    return mul(a, mul(a, a))


def basis(d):
    return [u for u in product(range(d + 1), repeat=3) if sum(u) == d]


def degree_map(cubics, n, d):
    # Columns are all d-3 degree monomial multiples of a generator column.
    assert all(sum(u) == 3 for c in cubics for i, j, u in c)
    return [[c.get((i, j, tuple(a - b for a, b in zip(u, v))), 0)
             for c in cubics for j in range(n) for v in basis(d-3)]
            for i in range(n) for u in basis(d)]


def eliminate(matrix):
    # Return rank, and in the invertible case determinant and common
    # denominator for all the entries of the inverse.
    n, m = len(matrix), len(matrix[0])
    a = [[Fraction(x) for x in row] + [Fraction(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    sign = 1
    rank = 0
    determinant = Fraction(1)
    for j in range(m):
        pivot = next((i for i in range(rank, n) if a[i][j]), None)
        if pivot is None:
            continue
        if pivot != rank:
            a[rank], a[pivot] = a[pivot], a[rank]
            sign *= -1
        pivot_value = a[rank][j]
        determinant *= pivot_value
        a[rank] = [x / pivot_value for x in a[rank]]
        for i in range(n):
            if i != rank:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[rank])]
        rank += 1
    if n != m or rank != n:
        return rank, None, None
    den = lcm(*(x.denominator for row in a for x in row[m:]))
    assert determinant.denominator == 1
    return rank, int(determinant * sign), den


def scalar(*terms):
    return {(0, 0, u): 1 for u in terms}


def main():
    x, y, z = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    a = {(0, 1, y): 1, (1, 0, x): -1, (1, 1, y): -1, (1, 1, z): -1}
    b = {(0, 0, x): 1, (0, 0, y): 1, (0, 0, z): 1,
         (0, 1, y): 1, (1, 0, x): -1, (1, 1, x): 1}
    roots = [{(0, 0, t): 1, (1, 1, t): 1} for t in (x, y, z)] + [a, b]
    assert all(mul(r, s) == mul(s, r) for r in roots for s in roots)
    cubics = list(map(cube, roots))
    assert eliminate(degree_map(cubics, 2, 3))[0] == 10
    rank, det, den = eliminate(degree_map(cubics, 2, 4))
    assert (rank, abs(det), den) == (30, 2916, 6)
    print('Commuting linear matrices, size 2. Ranks in degrees 3 and 4 are 10/20 and 30/30.')
    print(f'Degree 4 absolute determinant {abs(det)}, inverse denominator {den}.')
    ordinary = [cube(scalar(t)) for t in (x, y, z)]
    ordinary += [scalar((1, 1, 1)), scalar((2, 1, 0), (0, 2, 1), (1, 0, 2))]
    rank, det, den = eliminate(degree_map(ordinary, 1, 4))
    assert (rank, abs(det), den) == (15, 1, 1)
    print(f'Ordinary cubics. Degree 4 rank {rank}/15, absolute determinant {abs(det)}.')
    # Just one scalar-power example. Its optimality comes from the Lean proof.
    fifth = {(0, 0, x): 1, (0, 0, y): 2, (0, 0, z): 3}
    powers = list(map(cube, [scalar(x), scalar(y), scalar(z), scalar(x, y, z), fifth]))
    rank = eliminate(degree_map(powers, 1, 4))[0]
    assert rank == 14
    print(f'Five scalar cubes, one example. Degree 4 rank {rank}/15.')


if __name__ == '__main__':
    main()
