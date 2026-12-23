"""Small exact tests for the two time quantifiers and the one-product construction.

Python 3, standard library. This checks examples, not any asymptotic assertion.
"""
from itertools import product
from math import factorial
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O so that checks are enabled")


def vec(*positions):
    return tuple(positions.count(i + 1) - positions.count(-i - 1) for i in range(4))


# A term has the left and right scalar forms and its output coefficients,
# each in row-major order. For the Lean tensor formula, read output (i,k) as z=(k,i).
strassen = [
    (vec(1, 4), vec(1, 4), vec(1, 4)),
    (vec(3, 4), vec(1), vec(3, -4)),
    (vec(1), vec(2, -4), vec(2, 4)),
    (vec(4), vec(3, -1), vec(1, 3)),
    (vec(1, 2), vec(4), vec(-1, 2)),
    (vec(3, -1), vec(1, 2), vec(4)),
    (vec(2, -4), vec(3, 4), vec(1)),
]
school = [(vec(1 + 2*i+j), vec(1 + 2*j+k), vec(1 + 2*i+k))
          for i, j, k in product(range(2), repeat=3)]
scaled = [(tuple(2*x for x in a), tuple(3*x for x in b), c) for a, b, c in strassen]


def verify(scheme, d):
    for x, y, z in product(range(4), repeat=3):
        i, j = divmod(x, 2)
        l, k = divmod(y, 2)
        actual = sum(a[x] * b[y] * c[z] for a, b, c in scheme)
        if actual != d * (j == l and z == 2*i+k):
            return False
    return True


def pad_side(n, b):
    h, s = 0, 1
    while s < n:
        h, s = h + 1, s * b
    return h, s


def block_product(A, B, scheme, d):
    N = len(A)
    h, s = pad_side(N, 2)
    modulus = d * N**3 + 1
    dinv = -N**3 % modulus
    assert d * dinv % modulus == 1
    splits = 0

    def pad(M):
        return [[M[i][j] % modulus if i < N and j < N else 0
                 for j in range(s)] for i in range(s)]

    def mul(X, Y):
        nonlocal splits
        m = len(X)
        if m == 1:
            splits += 1
            return [[X[0][0] * Y[0][0] % modulus]]
        r = m // 2

        def combination(c, T):
            return [[sum(c[2*u+v] * T[i+r*u][j+r*v] for u, v in product(range(2), repeat=2))
                     % modulus for j in range(r)] for i in range(r)]

        Z = [[0] * m for _ in range(m)]
        for a, b, c in scheme:
            W = mul(combination(a, X), combination(b, Y))
            for u, v in product(range(2), repeat=2):
                if not c[2*u+v]:
                    continue
                for i, row in enumerate(W):
                    for j, x in enumerate(row):
                        Z[r*u+i][r*v+j] += c[2*u+v] * x
        return [[x * dinv % modulus for x in row] for row in Z]

    result = mul(pad(A), pad(B))
    assert splits == len(scheme)**h
    return [row[:N] for row in result[:N]], splits


def direct(A, B, mod):
    return [[sum(x*y for x, y in zip(row, col)) % mod for col in zip(*B)] for row in A]


for scheme, d in [(school, 1), (strassen, 1), (scaled, 6)]:
    assert verify(scheme, d)
    assert not verify(scheme, d+1) and not verify(scheme[:-1], d)
print("3 valid 2x2 integer certificates, 64 tensor coordinates each, 6 corrupt cases rejected")
rng = Random(183)
for n in range(1, 10):
    def matrix():
        return [[rng.randrange(-20, 21) for _ in range(n)] for _ in range(n)]
    A, B = matrix(), matrix()
    for alg, d in [(scaled, 6), (school, 1)]:
        C, _ = block_product(A, B, alg, d)
        assert C == direct(A, B, d * n**3 + 1)
print("18 recursive modular products agree with direct products, dimensions 1 through 9")

# Every corner is an ordered pair. The graph is K6 so checking a corner pair
# amounts to requiring four distinct vertices. Its six-cliques have 6! orders.
corners = list(product(range(6), repeat=2))
A = [[int(len(set(x + y)) == 4) for y in corners] for x in corners]
C, leaves = block_product(A, A, scaled, 6)
assert C == direct(A, A, 6 * len(A)**3 + 1)
total = sum(x * y for row, mask in zip(C, A) for x, y in zip(row, mask))
assert total == factorial(6) and total % 2 == 0
print(f"K6, K=2, N=36, scale=6, leaf products={leaves}, ordered={total}, cliques=1, residue mod 2=0")

# Finite prefix of the diagonal construction. Use the fixed menu above, not
# the unbounded certification search. The test focuses on first-success order,
# the two cutoffs, and exceptions, not the time of a universal simulation.
def assigned(j):
    return (j & -j).bit_length() - 1


def cap(j):
    n = 2**j
    h, _ = pad_side(n**2, 2)
    B = min(len(scheme)**h for scheme in (scaled, school))
    assert n**4 <= B <= 8 * n**6
    return B * 2**(j // (1 + assigned(j)))


def timely_bit(j):
    e = assigned(j)
    # Several forced delays and misses, including a stream that never succeeds.
    delay = 1 + (e % 4)
    if (j >> e) < 2 * delay + 1 or e == 6:
        return None
    if e == 7:
        return None  # a stream with a non-bit print
    elapsed = 2**(4*j) + 1
    if elapsed > cap(j):
        return None
    return (j + e + 1) % 2


seen, f = set(), {}
for j in range(1, 1025):
    e, y = assigned(j), timely_bit(j)
    f[j] = int(y == 0 and e not in seen)
    if e not in seen and y is not None:
        assert f[j] == 1-y
        seen.add(e)
for d in range(12):
    ones = {j for j in f if assigned(j) < d and f[j]}
    assert len(ones) <= d
    for j in f:
        e = assigned(j)
        out = int(j in ones) if e < d else int(timely_bit(j) == 0 and
            all(timely_bit(i) is None for i in range(1, j) if assigned(i) == e))
        assert out == f[j]
print(f"Diagonal schedule, 1024 dyadic sizes, 12 cutoffs, {len(seen)} first timely bits, {sum(f.values())} exceptional ones")
for N in (0, 1, 2, 36, 10**6):
    x = y = z = N+1
    s = min(x, y, z)
    blocks = (x//s + 1) * (y//s + 1) * (z//s + 1)
    assert s == N+1 and blocks == 8
print("Square application of generic Lean padding, 8 block slots of order N+1")
