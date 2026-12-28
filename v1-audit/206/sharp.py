"""Exact checks for Sharp.md. No generated code matrices at exponential length."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial, prod


def rank(rows, q):
    a = [list(map(F, row)) for row in rows]
    h = 0
    for j in range(q):
        p = next((i for i in range(h, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[h], a[p] = a[p], a[h]
        a[h] = [x / a[h][j] for x in a[h]]
        for i in range(h + 1, len(a)):
            a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[h])]
        h += 1
    return h


def small_sets(indices, k):
    for j in range(k + 1):
        for s in combinations(indices, j):
            yield frozenset(s)


def active(q, r):
    m = q + r
    points = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)[:m]
    assert len(points) == m
    universe = frozenset(range(m))
    K = frozenset(range(r, m))
    delta = prod(points[-1] - points[i] for i in range(r, m - 1))
    rows = [[z**j for j in range(q)] for z in points]
    modified = [v[:] for v in rows]
    modified[-1][-1] -= delta
    errors = list(small_sets(universe, r))
    for bad, matrix in enumerate((rows, modified)):
        assert rank(matrix, q) == q
        eligible = set()
        for s in small_sets(universe, q):
            v = [matrix[i] for i in s]
            d = rank(v, q)
            can = [rank(v + [[int(j == i) for i in range(q)]], q) == d
                   for j in range(q)]
            assert can == [len(s) == q and not (bad and s == K)] * q
            if all(can):
                eligible.add(s)
        failed = [z for z in errors if all(z & s for s in eligible)]
        assert failed == ([universe - K] if bad else [])
        blocks = [set(range(j, j + q)) for j in range(0, m - q + 1, q)]
        if K in blocks:
            i, j = min(blocks[0]), min(blocks[-1])
            blocks[0] = (blocks[0] - {i}) | {j}
            blocks[-1] = (blocks[-1] - {j}) | {i}
        assert len(set.union(*blocks)) == q * len(blocks)
        assert all(frozenset(b) in eligible and b != K for b in blocks)
        assert len(blocks) == m // q == r // q + 1
    constants = set()
    for s in combinations(range(m), q):
        # Form X^q - product(X - a_i) by coefficient arithmetic.
        poly = [1]
        for i in s:
            poly = [a - points[i] * b for a, b in zip([0] + poly, poly + [0])]
        assert poly[-1] == 1
        f = [-v for v in poly[:-1]]
        constants.add(f[0])
        agreement = [i for i, row in enumerate(rows)
                     if sum(x*y for x, y in zip(row, f)) == points[i]**q]
        assert agreement == list(s)
    assert len(constants) == comb(m, q)
    # Exact inverse-quadratic test by solving A x = e_last at the paper's
    # necessary lower limit on R. Use every possible edge in the first block.
    scale = F(1, 100)
    T = scale * points[-1]
    limit = 1 / (q * T**(2*q-2))
    for s in combinations(range(m), q):
        mat = [[F(i == j) for j in range(q)] + [F(i == q - 1)] for i in range(q)]
        for h in s:
            v = [(points[h]*scale)**j for j in range(q)]
            d = sum(y*y for y in v)
            for i in range(q):
                for j in range(q):
                    mat[i][j] += limit * v[i]*v[j]/d
        for i in range(q):
            mat[i] = [x/mat[i][i] for x in mat[i]]
            for j in range(q):
                if i != j:
                    mat[j] = [x - mat[j][i]*y for x, y in zip(mat[j], mat[i])]
        assert mat[-1][-1] > F(1, 2)
    print(f"q={q} r={r} answers={len(constants)} erasures={len(errors)} "
          f"failures=0,1 matching={m//q} scale boundary R={limit}")


for queries in (2, 3, 4):
    active(queries, queries + 1)
counts = {}
for order in permutations(range(7)):
    event = frozenset(order[:3])
    counts[event] = counts.get(event, 0) + 1
assert len(counts) == comb(7, 3) and set(counts.values()) == {factorial(3)*factorial(4)}
print("permutation partition:", len(counts), "events of", min(counts.values()), "orders")
for s in range(4, 10):
    for c in (1, 2, 3):
        for j in range(s):
            pairs = [(i, i ^ (1 << j)) for i in range(c, 2**s)
                     if not (i >> j & 1) and (i ^ (1 << j)) >= c]
            assert len({x for pair in pairs for x in pair}) == 2 * len(pairs)
            assert len(pairs) >= 2**(s-1) - c
print("toggle matchings verified for 4 <= s <= 9, 1 <= c <= 3")
for q in range(2, 9):
    for s in range(15*q, 15*q+6):
        c = (2**s + q - 1) % 3 + 1
        r = (2**s + q - c) // 3
        n = r + q + 2**s - c
        k = s + q
        assert n == 4*r and k >= 16*q and 2**(s-1) - c > r >= q
        if s == 15*q and q in (2, 3):
            print(f"q={q} k={k} n={n} r={r} c={c} C={comb(r+q,q)}")
print("42 parameter checks at or beyond the theorem threshold")

for q in range(2, 9):
    for b in range(31*q-2, 31*q+3):
        for r in (2**b, 2**b+1, 2**(b+1)-1):
            s = r.bit_length()+1
            assert s+q >= 32*q
            assert 2**(s-1) > r and 2**s <= 4*r <= 7*r-q
print("105 checks of the arbitrary large radius construction")
