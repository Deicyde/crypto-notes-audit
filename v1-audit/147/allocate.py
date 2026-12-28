"""Exact arithmetic certificates for the allocation example in Allocate.md."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

m = 2**23
L = (32 * m).bit_length() - 1
assert 2**L == 32 * m
k = L**2
n = 10**5 * m * k
R = (n + 16 * m - 1) // (16 * m)
assert n == 16 * m * R and 2 < R <= m-2 <= n-R
# Giving auxiliary gate h the core index h mod R covers every core index.
powers = []
r = R
while r <= n:
    num = (600 * k)**2 * r
    v = isqrt((num - 1) // n) + 1
    assert n * (v-1)**2 < num <= n * v**2
    powers.append(v + 160 * L)
    r *= 2
S = sum(powers)
assert len(powers) == L and r == 2*n
assert min(powers) >= 7 and 1000 * m * S <= 23 * n
print("m k n R", m, k, n, R)
print("number of levels, first and last power, sum", len(powers), powers[0], powers[-1], S)

eps = Q(1, 16*n)
h = Q(1, 16)
# Endpoint checks suffice for each affine perturbation. Every changed gate
# has absolute ratio at most (1+h)/(10-h), even with different perturbations.
for x, y, e in product(range(2), range(2), (0, h)):
    a = 10 - 11*x + 2*y - e
    assert (a > 0) == (not x or y)
    assert abs(a) >= 1-h
    assert (abs(a) <= 1+h) if x else (a >= 10-h)
for t in (0, 1, R):
    for e in (0, h):
        q = Q(1, 2) - t + e
        assert (q > 0) == (t == 0)
        assert abs(q) >= Q(1, 2)-h
        if t:
            assert abs(q) <= t
assert (1+h)/(10-h) < Q(1, 8)
# For t >= 1, each target's margin ratio is <= 2t <= 2**t.
# Squared powers of both targets and at least t changed gates.
assert 2**4 * Q(1, 8)**2 == Q(1, 4)
assert 2 * R < 2**(2 * min(powers)) and S >= min(powers)
print("mass away from the zero core relative to its weight < 1")

# All batches except the exact core for the two level-zero targets
# contain a coefficient of magnitude eps. Their cost exceeds the gain.
assert all(Q(u, 20)*eps < Q(1, 2)-h for u in powers)
u = powers[0]
b = Q(u, 20)
assert 1/(Q(1, 2)+h) >= Q(40, u)
assert b >= 2 * (Q(1, 2)+h)
assert 5**u > 2**(u+1)
assert 2 * R > R and R < 6*m*S
print("core scale", b, "maximum other scale", max(powers)*eps/20)
print("two maximizing choices, each sells", R, "bits")
