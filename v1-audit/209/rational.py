"""Check both sides of the degree n-2 error threshold using rational arithmetic."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd


def det(rows):
    if not rows:
        return 1
    return sum((-1)**i * det([r[:i]+r[i+1:] for r in rows[1:]])
               for i, x in enumerate(rows[0]) if x)


def relations(k):
    # A minimal affine representation has coordinate rank k-1.
    for basis in combinations(list(product([0, 1], repeat=k))[1:], k-1):
        c = tuple((-1)**j * det([r[:j]+r[j+1:] for r in basis]) for j in range(k))
        if 0 not in c and sum(c):
            scale = gcd(*c) * (1 if sum(c) > 0 else -1)
            yield tuple(sorted(x//scale for x in c))


def patterns(n):
    out = {}
    for k in (2, 3, 4):
        for c in sorted(set(relations(k))):
            allowed = [row for row in product([0, 1], repeat=k)
                       if sum(u*v for u, v in zip(c, row)) == 0]
            for rows in combinations_with_replacement(allowed, n):
                X = tuple(sum(b << i for i, b in enumerate(col)) for col in zip(*rows))
                if 0 not in X and len(set(X)) == k:
                    out[tuple(sorted(x.bit_count() for x in X))] = (X, c)
    if n == 5:
        out[(2, 3, 3, 3, 3)] = ((28, 19, 11, 7, 24), (-2, -1, -1, 2, 3))
    return out


def witness(n, key, X, c):
    assert tuple(sorted(x.bit_count() for x in X)) == key
    assert sum(c) and len(X) == len(c) == len(set(X)) and all(c)
    assert all(0 < x < 2**n for x in X)
    p = [1] * (2**n)
    p[0] = 0
    for x, a in zip(X, c):
        p[x] += (-1)**x.bit_count() * Q(a, sum(c))
    assert {x for x, v in enumerate(p) if v != int(bool(x))} == set(X)
    for i in range(n):
        for j in range(2**n):
            if j & (1 << i):
                p[j] -= p[j ^ (1 << i)]
    assert max(j.bit_count() for j, a in enumerate(p) if a) <= n-2


# n, dual prices by layer and denominator, primal orbit multiplicities and denominator.
# A represents Hamming weight ten. Constant one has mass one before normalization.
data = [
    (3, [2,1,2], 5, '112:6 123:3 2223:2', 5),
    (4, [1,1,1,1], 3, '123:4 224:1', 1),
    (5, [3,2,1,2,3], 6, '123:8 134:7 224:8 235:3 23333:3', 3),
    (6, [3,2,1,1,2,3], 5, '134:30 224:12 235:30 336:5 2334:15 2444:6', 5),
    (7, [6,5,3,2,3,5,6], 11, '134:18 145:59 235:142 336:77 347:11 2444:89 3345:30', 11),
    (8, [5,4,3,2,2,3,4,5], 9, '145:8 235:16 246:12 336:8 347:8 448:1 3455:16 4446:8', 1),
    (9, [9,8,6,4,3,4,6,8,9], 16, '156:36 246:144 336:124 448:36 459:4 3455:77 3556:11 4446:21 4557:144', 4),
    (10, [6,5,4,3,2,2,3,4,5,6], 10, '156:20 336:120 257:90 448:34 459:20 55A:2 4466:91 4567:42 4557:108 5568:56', 2),
]


def check(n, prices, denom, recipe, base):
    t = patterns(n)
    a = [Q(1)] + [Q(x, denom) for x in prices]
    assert len(a) == n+1 and min(a) > 0
    assert all(sum(a[i] for i in e) >= 1 for e in t)
    # No nonzero error set lies in a single layer if the origin is correct.
    assert all(4*min(a[1:])+max(a[i], a[j]) >= 1
               for i, j in combinations(range(1, n+1), 2))
    cost = sum(comb(n, k)*p for k, p in enumerate(a))
    mass = Q(1)
    counts = [0]*n
    for token in recipe.split():
        key, m = token.split(':')
        e = tuple(int(x, 11) for x in key)
        witness(n, e, *t[e])
        z = Q(int(m), base)
        mass += z
        for j in e:
            counts[j-1] += z
    assert mass == cost and counts == [comb(n, i) for i in range(1, n+1)]
    assert Q(1, 2**n) < 1/mass <= Q(1, 3)
    print(f'n={n}  degree={n-2}  layer patterns checked={len(t)}  optimum error={1/mass}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    for entry in data:
        check(*entry)
