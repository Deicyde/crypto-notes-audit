"""Compare three laws on generator matrices using integer counts only."""
from itertools import product
from fractions import Fraction as Q
from math import comb, prod
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def magnitude(f):
    """Return b such that 2^b <= f < 2^(b+1)."""
    assert f > 0
    a, d = f.numerator, f.denominator
    b = a.bit_length() - d.bit_length()
    if a << max(0, -b) < d << max(0, b):
        b -= 1
    assert d << max(0, b) <= a << max(0, -b) < d << (max(0, b)+1)
    return b


def volume(n, q, w):
    return sum(comb(n, j)*(q-1)**j for j in range(min(w, n)+1))


def subspaces(n, k, q):
    a = 1
    for j in range(1, k+1):
        a, r = divmod(a*(q**(n-k+j)-1), q**j-1)
        assert not r
    return a


def reduced(n, k, q):
    """Counts by first pivot. For pivot i the first row has n-k-i free entries."""
    count = total = subspaces(n, k, q)
    cells = []
    for i in range(n-k+1):
        rest, rem = divmod(count*(q**(n-i-k)-1), q**(n-i)-1)
        assert rem == 0
        r = n-k-i
        base, rem = divmod(count-rest, q**r)
        assert not rem
        cells.append((base, r))
        count = rest
    assert count == 0 and sum(a*q**r for a, r in cells) == total
    return cells, total


def rref(M, q):
    # Small prime fields only.
    rows = [list(row) for row in M]
    t = 0
    for j in range(len(rows[0])):
        i = next((i for i in range(t, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[i], rows[t] = rows[t], rows[i]
        u = pow(rows[t][j], -1, q)
        rows[t] = [u*a % q for a in rows[t]]
        for i in range(len(rows)):
            if i != t:
                rows[i] = [(a-rows[i][j]*b) % q for a, b in zip(rows[i], rows[t])]
        t += 1
    return tuple(map(tuple, rows)) if t == len(rows) else None


def small(q, n):
    k = 2
    words = list(product(range(q), repeat=n))
    uniform, conditioned, charts = Counter(), Counter(), Counter()
    all_mom = full_mom = 0
    for x, y in product(words, repeat=k):
        w = n-x.count(0)
        uniform[w] += 1
        # Flag with singleton parts 0, e1, e2 and gain q.
        moment = prod(1+q*((a == 0)+(b == 0)+(a == b))+q*q*(a == b == 0)
                      for a, b in zip(x, y))
        all_mom += moment
        basis = rref((x, y), q)
        if basis is not None:
            full_mom += moment
            conditioned[w] += 1
            charts[basis] += 1
    assert set(charts.values()) == {(q*q-1)*(q*q-q)}
    assert all_mom == (q**k * 5)**n and full_mom < sum(conditioned.values()) * 5**n
    cells, total = reduced(n, k, q)
    assert total == len(charts)
    for w in range(n+1):
        assert sum(v for i, v in uniform.items() if i <= w) == q**n*volume(n, q, w)
        assert sum(v for i, v in conditioned.items() if i <= w) == (q**n-q)*(volume(n, q, w)-1)
        assert sum(n-m[0].count(0) <= w for m in charts) == sum(a*volume(r, q, w-1) for a, r in cells)
    mean = sum(c*(q+1)**(n-w) for w, c in conditioned.items())
    assert Q(mean, sum(conditioned.values())) == Q((2*q)**n-(1+q)**n, q**n-1)
    print("q", q, "n", n, "matrices", q**(n*k), "full rank", sum(charts.values()), "codes", total,
          "rank-two means", Q(all_mom, q**(n*k)), Q(full_mom, sum(charts.values())))


for q0, n0 in ((2, 5), (3, 4), (5, 3)):
    small(q0, n0)

q, n, k = 2**14, 240, 120
assert q >= 10**4 and n//(4*60) == 1
threshold = q**180//4**n
assert (q+1)**145 < threshold <= (q+1)**146 and threshold == 2**2040
w = n-146
cells, total = reduced(n, k, q)
assert cells[0][0]*q**(n-k)*2 > total
tail = Q(229, 100)**n / threshold
fixed = Q(volume(n, q, w), q**n)
full = Q(volume(n, q, w)-1, q**n-1)
systematic = Q(sum(a*volume(r, q, w-1) for a, r in cells), total)
assert full < fixed < tail < Q(1, 2**1752)
assert systematic > Q(1, 2*q**27) and systematic > 2**1373*tail
for s, x in (("independent", fixed), ("full rank", full), ("Markov", tail),
             ("row reduced", systematic), ("row reduced / Markov", systematic/tail)):
    print("floor(log2)", s, magnitude(x))

# An actual list failure requires 180 zero coordinates, not just 146.
lines = (q**k-1)//(q-1)
a = Q(volume(n, q, 60)-1, q**n-1)
upper = lines*a
lower = upper - comb(lines, 2)*a*a
assert lower > 0 and upper < Q(1, 2**16)
assert magnitude(lower) == magnitude(upper)
print("floor(log2) true failure, both bounds", magnitude(lower), magnitude(upper))
print("floor(log2) relative interval width", magnitude((upper-lower)/upper))
