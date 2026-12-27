"""Exhaustive small induced-matching partitions and independent charge checks."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from fractions import Fraction as Q


if not __debug__:
    raise SystemExit("Run without Python optimization to enable assertions.")


def bit_positions(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length() - 1
        mask -= x


def templates(n):
    # A batch consists of all selected diagonal pairs of a permuted submatrix.
    # Its entire off-diagonal must lie outside the dropped set.
    for length in range(1, n + 1):
        for rows in combinations(range(n), length):
            for cols in permutations(range(n), length):
                batch = sum(1 << (n*i+j) for i, j in zip(rows, cols))
                rect = sum(1 << (n*i+j) for i in rows for j in cols)
                yield batch, rect ^ batch


def minimum_count(n, dropped, options):
    possible = [[] for _ in range(n*n)]
    for batch, cross in options:
        if batch & dropped == batch and cross & dropped == 0:
            for i in bit_positions(batch):
                possible[i].append(batch)

    @lru_cache(None)
    def count(left):
        if not left:
            return 0
        pivot = (left & -left).bit_length() - 1
        return 1 + min(count(left ^ batch) for batch in possible[pivot]
                       if batch & left == batch)

    return count(dropped)


for n in range(1, 5):
    options = list(templates(n))
    tight = Counter()
    for dropped in range(1 << (n*n)):
        kept = n*n - dropped.bit_count()
        row_counts = [n - ((dropped >> (i*n)) & ((1 << n)-1)).bit_count()
                      for i in range(n)]
        B = minimum_count(n, dropped, options)
        local = sum(Q(n-s, 1+s) for s in row_counts)
        bound = Q(n*(n*n-kept), n+kept)
        assert B >= local >= bound
        if B == bound:
            tight[kept] += 1
            assert len(set(row_counts)) == 1
            assert row_counts[0] in (0, 1, n-1, n)
    assert set(tight) == {0, n, n*(n-1), n*n}
    print(f"n={n}: checked {1 << (n*n)} masks. Equality (kept: count) {dict(sorted(tight.items()))}")

# h x h x h block inside an a x b x c index box. Check the lower bound
# h^(2+gamma) >= volume * min(a,b,c)^(gamma-1) without using real powers.
cases = 0
for a, b, c, h in product(range(1, 10), repeat=4):
    v = min(h, a)*min(h, b)*min(h, c)
    t = min(a, b, c)
    for i, j in [(0, 1), (1, 7), (1, 4), (1, 2), (1, 1)]:
        assert h**(2*j+i) * t**(j-i) >= v**j
        cases += 1
print(f"Checked {cases} unequal and padded block cases at five rational exponents.")

# With delta=1/2 the exact exponent satisfies eta * ln 2 = 2^(-40).
delta = Q(1, 2)
q = 2**int(4/delta)
eta_log_two = (delta/2)**2 / (2*q**4 * 8)
assert q == 256 and eta_log_two == Q(1, 2**40)
print("Schoolbook grid: eta * ln 2 = 2^(-40), so eta > 2 * 2^(-41).")

# For fixed sum w, a one-coordinate pair has c[w] possible first endpoints.
# Test the exact squared-batch bound by grouping all pairs on small grids
# by their sum and the first d coordinates of their first endpoint. A real batch
# need not refine these groups. Its injection into the other coordinates
# gives the same bound on its size at any fixed sum. This checks the
# upper bound by realizing its value via the auxiliary groups.
grids = 0
for q0 in range(2, 6):
    c = Counter(x+y for x, y in product(range(q0), repeat=2))
    T = sum(w*w for w in c.values())
    assert T == (2*q0**3 + q0)//3
    for m in range(1, 4):
        points = list(product(range(q0), repeat=m))
        for d in range(m+1):
            groups = Counter((tuple(x+y for x, y in zip(u, v)), u[:d])
                             for u, v in product(points, repeat=2))
            assert sum(w*w for w in groups.values()) == q0**(2*d)*T**(m-d)
            grids += 1
assert Q(3*q*q, 2*q*q+1)**2 > 2
assert Q(1, 4) + Q(3, 4)*Q(1, 16) - Q(1, 4) == Q(3, 64)
print(f"Checked {grids} grid identities. q=256 gives alpha > 1/16 and excess > 3/64 at tau=9/4.")

# A complete valid coloring of the 256^5 grid uses parity of coordinate sum.
# All near displacements have squared norm one, so exhaust these directly.
m, kappa = 5, Q(1, 4)
window = m*kappa
mean = Q(m*(q*q-1), 6)
u, v = (2, 0, 0, 0, 0), (0, 0, 0, 28, 232)
x, y = (0, 0, 0, 0, 0), (2, 0, 0, 28, 232)


def dist(a, b):
    return sum((i-j)**2 for i, j in zip(a, b))


def label(a, b):
    return tuple(i+j for i, j in zip(a, b)), dist(a, b), sum(a) % 2


assert all(0 <= i < q for p in (u, v, x, y) for i in p)
assert 1 < window < 2
assert 2**m * q**int(window) == 8192
near = [p for p in product(range(-1, 2), repeat=m)
        if 0 < sum(i*i for i in p) < window]
assert len(near) == 10 and all(sum(p) % 2 == 1 for p in near)
assert label(u, v) == label(x, y)
assert dist(u, v) == 54612 and abs(dist(u, v)-mean) < window/2
assert dist(u, y) == dist(x, v) == 54608
assert abs(dist(u, y)-mean) >= window/2
assert sum(i != j for i, j in zip(u, x)) == 1 < window <= dist(u, x)
print(f"m={m} parity coloring: label {label(u,v)}, both crosses kept, Hamming distance 1.")
