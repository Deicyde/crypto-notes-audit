"""Exact checks of the constants and the averaging in Note 139, Lemma 20.2."""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor


def corners(x):
    lo = floor(x)
    t = x - lo
    return [(lo, 1 - t), (lo + 1, t)] if t else [(lo, F(1))]


def unit(m, n):
    a = F(m*m - n*n, m*m + n*n)
    b = F(2*m*n, m*m + n*n)
    assert a*a + b*b == 1
    return a, b


def avg(x, y, tied):
    """E of the signed measurement in grid units, with or without adjoint reuse."""
    values = [(a, b, p*q) for (a, p), (b, q) in product(corners(x), corners(y))]
    if tied:
        return sum(p*(a*a - b*b) for a, b, p in values)
    return sum(p*q*(a*c - b*d) for (a, b, p), (c, d, q) in product(values, repeat=2))


# One controlled rotation on x,0. Removing the deterministic shrink leaves
# four input/copy operations and one gate, the same five backwards, and Z.
q, scale = 2, 128
a, b = unit(1024, 1)
target = a*a - b*b
indep, reused = [avg(scale*a, scale*b, t)/scale**2 for t in (False, True)]
assert indep == target and 0 < reused < target
gamma = target - reused
print("q=2 controlled, correlation", gamma)
print("independent weighted mean", (indep - reused)**q / 2**22)
print("shared with adjoint, weighted mean", (reused - reused)**q / 2**22)

a, b = unit(169, 70)
assert a > b and round(scale*a) == round(scale*b) == 91
print("nearest rounding, correlation before and after", a*a - b*b, 0)


# The first coordinate is the system, the second the environment. On the
# uniform vector, W has eigenvalue z and the outward rounding gives lambda.
def entry(j, i, n, copies):
    a, b = unit(5, 2)
    return ((F(j//copies == i) + (a-1)/n) / 4, b/(4*n))


def gram(R, i, j):
    real = imag = F(0)
    for row in R:
        a, b = row[i]
        c, d = row[j]
        real += a*c + b*d
        imag += a*d - b*c
    return real, imag


s = F(3, 4)
q = 4
n, copies = 4, 16
grid = 64
V = [[entry(j, i, n, copies) for i in range(n)] for j in range(n*copies)]
R = [[tuple(F(ceil(grid*s*a), grid) for a in x) for x in row] for row in V]
assert all(grid*s*a % 1 for row in V for x in row for a in x)
for i, j in product(range(n), repeat=2):
    assert gram(V, i, j) == (F(i == j), 0)
    assert gram(R, i, j) == (s*s*int(i == j) + (F(9, 8) - s*s)/4, 0)
for row in R:
    assert tuple(4*sum(x) for x in zip(*row)) == (s, s)
print("64 by 4 isometry, squared norm after outward rounding", F(9, 8))


def power(n):
    # Two Hadamard-pair gates and their adjoints, one sign per copy.
    # The fixed basis bra and ket each introduce two single-qubit factors.
    return s**4 * (s**5 * F(9, 8)**n)**q


assert power(14) < 1 < power(15)
print("four-copy value with 14 and 15 repeated gates", *(f"{float(power(n)):.8f}" for n in (14, 15)))

# Square k-qubit operations. Compute the common row sum of the rounded
# identity plus rank-one correction by grouping equal entries.
a, b = unit(5, 2)
for k in range(1, 65):
    n = 2**k
    g = n*q
    x, y = (a-1)/n, b/n
    real = F(ceil(g*s*(1+x))+(n-1)*ceil(g*s*x), g)
    imag = F(n*ceil(g*s*y), g)
    assert (real, imag) == (s, s)
    assert real**2+imag**2 == F(9, 8)
    for j in range(k+2):
        t = 2**j
        assert F(n*ceil(t*s*y), t) >= 1
        assert ceil(t*s*(1+x)) > 0
print("square gate widths checked", 1, "through", 64)
for j in range(6):
    grid = 2**j
    row = V[0]
    imag = sum(F(4*ceil(grid*s*v), grid) for u, v in row)
    real = sum(F(4*ceil(grid*s*u), grid) for u, v in row)
    assert imag >= 1 and real > 0
print("64 by 4 outward failure checked at all h=0,...,6")
