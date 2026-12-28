"""Run with python3 -I -B lamps.py. No third-party packages required."""
from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random

if not __debug__:
    raise RuntimeError("enable assertions")
q = 1 << 16
off = [j for j in range(16) if j not in (8, 9)]
fibers = [gcd(1 + (1 << j), q - 1) for j in off]
assert max(fibers) == 17
assert (q // 2 - 2) // 4 > 17 + 9
print("off-phase indices", off)
print("maximum fiber sizes", fibers)

# A full cycle certifies that all nonzero residues are units.
exp = []
a = 1
for _ in range(q - 1):
    exp.append(a)
    a <<= 1
    if a >= q:
        a ^= 0x1100B
assert a == 1 and set(exp) == set(range(1, q))
log = {x: k for k, x in enumerate(exp)}


def mul(x, y):
    return exp[(log[x] + log[y]) % (q - 1)] if x and y else 0


def power(x, k):
    assert k > 0
    return exp[k * log[x] % (q - 1)] if x else 0


def trace(x):
    z = 0
    for _ in range(16):
        z ^= x
        x = mul(x, x)
    assert z in (0, 1)
    return z


def bar(x):
    return power(x, 256)


def linear(coef, x):
    z = 0
    for c in coef:
        z ^= mul(c, x)
        x = mul(x, x)
    return z


def transformed(coef, t):
    return [mul(c, power(t, 1 + (1 << j))) for j, c in enumerate(coef)]


def rank(coef):
    basis = {}
    for j in range(16):
        r = linear(coef, bar(1 << j))
        while r:
            p = r.bit_length()
            if p not in basis:
                basis[p] = r
                break
            r ^= basis[p]
    return len(basis)


def xor(a, b):
    return [x ^ y for x, y in zip(a, b)]


def rank_one_necessary(b):
    return power(b[1], 3) == mul(power(b[0], 2), b[2])


rng = Random(19378)
rand = lambda: rng.randrange(q)
counts = Counter()
for i in range(256):
    x, y, t, t2, r, s, h, k, l = [rand() for _ in range(9)]
    z2, z3 = bar(r), s ^ mul(t, bar(x))
    S, T = r ^ mul(t, y), z3
    # Right multiplication by types 1, 2 and 3 separately.
    assert s == (z3 ^ mul(t, bar(h))) ^ mul(t, bar(x ^ h))
    u, v = rand(), rand()
    assert u ^ mul(x, y) == (u ^ mul(x, k)) ^ mul(x, y ^ k)
    assert v ^ mul(mul(x, x), y) == (v ^ mul(mul(x, x), k)) ^ mul(mul(x, x), y ^ k)
    assert S == bar(z2 ^ mul(bar(y), bar(l))) ^ mul(t ^ l, y)
    # An arbitrary binary bilinear form plus sample endpoint phases.
    a = [rand() for _ in range(16)]
    b = transformed(a, t)
    direct = trace(mul(S, linear(a, T)))
    separated = (trace(mul(r, linear(a, s))) ^
                 trace(mul(mul(t, y), linear(a, s))) ^
                 trace(mul(r, linear(a, mul(t, bar(x))))) ^
                 trace(mul(y, linear(b, bar(x)))))
    assert direct == separated
    diff = xor(b, transformed(a, t2))
    p, c = rand(), rand()
    shifted = diff.copy()
    shifted[8] ^= p
    shifted[9] ^= c
    assert linear(shifted, bar(x)) == linear(diff, bar(x)) ^ mul(p, x) ^ mul(c, mul(x, x))
    assert not rank_one_necessary(diff)
    d = rank(shifted)
    assert d >= 2
    counts[d] += 1
print("256 paired samples with phase shifts, ranks", sorted(counts.items()))

# Stress the exceptional case B(U,V) = Tr(U) Tr(V).
# After t=1 the three coefficients are all 1. Check every t' in K.
ones = [1] * 16
assert rank(transformed(ones, 0)) == 0 and rank(transformed(ones, 1)) == 1
roots = []
for t2 in range(q):
    b = [1 ^ power(t2, k) for k in (2, 3, 5)]
    if rank_one_necessary(b):
        roots.append(t2)
assert {0, 1} <= set(roots) and len(roots) <= 9
print("rank-one necessary polynomial roots for trace product at t=1", roots)
print("unshifted ranks at these roots",
      [rank(xor(ones, transformed(ones, t2))) for t2 in roots])

# Each ordinary pair has weight 2/q, as does the one containing zero.
ordinary = Fraction(1, 8)
exceptional = ordinary - Fraction(1, q)
lower = ((q // 2 - 1) * ordinary + exceptional) * Fraction(2, q)
assert lower == ordinary - Fraction(2, q**2)
assert Fraction(1, 9) < Fraction(119, 1024) < exceptional < lower < ordinary
print("lower bounds, absorbable and nonabsorbable", exceptional, lower)

# Tr(UV) has seven consecutive zero coefficients away from the two phases.
a = [1] + [0] * 15
ranks = Counter()
for _ in range(256):
    t, t2 = rng.sample(range(q), 2)
    d = xor(transformed(a, t), transformed(a, t2))
    d[8], d[9] = rand(), rand()
    assert rank(d) >= 8
    ranks[rank(d)] += 1
assert (1 - Fraction(1, 2**4)) / 4 == Fraction(15, 64)
print("256 shifted trace-product monomial samples, ranks", sorted(ranks.items()))
