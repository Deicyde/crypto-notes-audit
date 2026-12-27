"""Exact four-point sanity check. This size is below the growth threshold."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product

G = set(permutations(range(4)))


def mul(g, h):
    return tuple(g[x] for x in h)


def inv(g):
    return tuple(g.index(i) for i in range(4))


def sign(g):
    return (-1) ** sum(a > b for i, a in enumerate(g) for b in g[i + 1:])


def collisions(support, t):
    total = 0
    for x in permutations(range(4), t):
        counts = Counter(tuple(g[i] for i in x) for g in support)
        total += sum(c * c for c in counts.values())
    return Fraction(total, len(support)**2)


A = {g for g in G if sign(g) == 1}
s = (1, 2, 3, 0)
S = A | {s}
assert len(A) == 12 and len(S) == 13 and inv(s) not in S
assert {mul(g, h) for g, h in product(S, repeat=2)} == G
assert inv(s) in {inv(g) for g in S}
assert {mul(g, h) for g, h in product(S, A)} == G
assert Counter(mul(g, h) for g, h in product(A, repeat=2)) == Counter({g: 12 for g in A})
assert all(24 * Fraction(int(g in A), len(A)) == 1 + sign(g) for g in G)
scores = [collisions(A, t) for t in range(5)]
assert scores == [1, 1, 1, 2, 2]
print('Uniform even walk. Support of every positive power: 12 of 24.')
print('Signed pointwise error: 0. Collision scores for t=0 through 4:', *scores)
print('Positive words of length at most 1 reach 13 elements. Length 2 reaches all 24.')
print('The inverse of (0 1 2 3) takes two positive letters or one inverse letter.')
print('The growth threshold is not met on four points.')
