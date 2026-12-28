"""Rational checks for the fixing argument. Run with Python 3."""
from fractions import Fraction as F
from itertools import combinations
from math import comb

# All feasible triples of independent hit equations are enough. Any consistent
# subset extends to full rank by adjoining coordinate equations a_i = 1.
def solve(rows):
    a = [[F((r >> i) & 1) for i in range(3)] + [F(1)] for r in rows]
    for i in range(3):
        j = next((j for j in range(i, 3) if a[j][i]), None)
        if j is None:
            return
        a[i], a[j] = a[j], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for j in range(3):
            if j != i:
                a[j] = [x - a[j][i] * y for x, y in zip(a[j], a[i])]
    return tuple(r[-1] for r in a)


points = range(1, 8)
w = {x: 1 if x.bit_count() == 2 else 2 for x in points}
assert sum(w.values()) == 11
forms = [a for eq in combinations(points, 3) if (a := solve(eq))]
assert len(forms) == 29
def score(a):
    return sum(w[x] for x in points if sum(a[i] for i in range(3) if x >> i & 1) == 1)
assert max(map(score, forms)) == 6
hits = [sum(w[s] for s in points if (s & x).bit_count() == 1) for x in points]
assert hits == [6] * 7
b = F(5, 11)
e = b / (1 + b)
assert e == F(5, 16) and F(1, 8) <= e <= F(1, 3)
assert (1 - e) * b == e and b / e == F(16, 11)
print("three bits:", len(forms), "independent systems, maximum score 6 of 11")
print("weighted hits", *hits, "conditional error", b, "optimal error", e)

# Antichain fraction <= 1/sqrt(k+1), stated without floating-point arithmetic.
for k in range(1, 2049):
    assert comb(k, k // 2)**2 * (k+1) <= 4**k
print("central binomial bounds through 2048")

# Exceptional scales span the ratio A K L. Check log2(A K L) <= 2 B,
# cancelling the common 2^B factor and comparing only integer bit lengths.
for d in range(1, 129):
    for g in range(4, 129):
        B = g * 2**(3*d-2)
        K, L = 2 * B, d * 2**g
        assert (K*L - 1).bit_length() <= B
        assert B >= g
        assert B == g*2*8**(d-1)
        assert (2*B + 23)//24 == (B+11)//12
print("exceptional scale bounds for degrees 1..128 and g=4..128")
assert F(3, 2) * F(1, 3) + F(1, 2) * F(1, 12) == F(13, 24)
assert 1 - F(4, 16) - F(1, 5) - F(13, 24) == F(1, 120)
for d in range(1, 6):
    print("degree", d, "excluded at m >=", 5*d*((8**d + 11)//12))
print("support gap at the cutoff", F(1, 120))
