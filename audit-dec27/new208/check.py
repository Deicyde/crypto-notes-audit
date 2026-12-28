"""Independent integer checks. No external packages. Python 3.10+."""
import math
from fractions import Fraction
from itertools import product


def subsets(m):
    t = m
    while True:
        yield t
        if not t:
            break
        t = (t - 1) & m


def faces(n):
    """Free bits m, fixed ones z. Sums for a truth table use parity bit masks."""
    out = [[] for _ in range(n + 1)]
    for m in range(1 << n):
        pos = sum(1 << t for t in subsets(m) if not t.bit_count() % 2)
        neg = sum(1 << t for t in subsets(m) if t.bit_count() % 2)
        for z in subsets(((1 << n) - 1) ^ m):
            out[m.bit_count()].append((pos << z, neg << z))
    return out


def diff(mask, pair):
    a, b = pair
    return (mask & a).bit_count() - (mask & b).bit_count()


def coefficients(values):
    """Multilinear interpolation by subtracting all previous monomials."""
    co = []
    for x, v in enumerate(values):
        co.append(v - sum(co[t] for t in subsets(x) if t != x))
    return co


def cube(n):
    fs = faces(n)
    size = 1 << n
    counts = [0] * (n + 1)
    mixed = 0
    for mask in range(1 << size):
        bit = [mask >> x & 1 for x in range(size)]
        co = coefficients(bit)
        for d in range(n + 1):
            ds = [diff(mask, pair) for pair in fs[d+1]] if d < n else []
            g = math.gcd(*ds)
            assert g == math.gcd(*(a for m, a in enumerate(co) if m.bit_count() > d))
            assert all(abs(a) <= 1 << d for a in ds)
            counts[d] += g != 1
            if d == n-2 and g == 1 and all(abs(a) != 1 for a in ds):
                mixed += 1
        # Real Walsh sums via negative-parity masks, independent of interpolation.
        for m, neg in enumerate(negatives[n]):
            signed = size - 2*(mask ^ neg).bit_count()
            raw = mask.bit_count() - 2*(mask & neg).bit_count()
            assert signed == (size if m == 0 else 0) - 2*raw
    print(f"n={n}: {1<<size} tables, degree <= d over some field for d=0..n: {counts}")
    if n >= 2:
        print(f"  degree <= {n-2} over some field on each facet but no field globally: {mixed}")


def examples():
    for d in range(1, 10):
        # Every allowed nonzero face magnitude, including the upper endpoint.
        pts = [x for x in range(1 << (d+1)) if x.bit_count() % 2 == 0]
        assert len(pts) == 2**d
        mask = 0
        for m, x in enumerate(pts, start=1):
            mask |= 1 << x
            assert mask.bit_count() == m
    for n in range(4, 13):
        base = (["0000","1010","1001","0110","0101"] if not n%2 else
                ["00000","11000","01100","10111","00011"])
        rows = [int(str(int(i in (1,2))) * (n-len(x)) + x, 2) for i,x in enumerate(base)]
        assert len(set(rows)) == 5 and all(x.bit_count() % 2 == 0 for x in rows)
        size = 1 << n
        bit = [int(x in rows) for x in range(size)]
        co = coefficients(bit)
        assert co[-1] == 5 * (-1)**n
        assert math.gcd(*(a for m,a in enumerate(co) if m.bit_count() >= n-1)) == 1
        for i, b in product(range(n), range(2)):
            v = [val for x,val in enumerate(bit) if x >> i & 1 == b]
            face = coefficients(v)[-1] * (-1)**(n-1)
            assert face == (3 if b == 0 else -2)
        sign = sum((1-2*b) * (-1)**x.bit_count() for x,b in enumerate(bit))
        assert sign == -10
        if n <= 5:
            print(f"n={n}: full coefficient, bit={Fraction(5,size)}, sign={Fraction(sign,size)}")
    print("Facets and global degree checked for the five-row family through n=12.")


negatives = [[sum(1 << x for x in range(1 << n) if (m & x).bit_count() % 2)
              for m in range(1 << n)] for n in range(5)]
for dim in range(5):
    cube(dim)
examples()


def majority_test(m):
    n = 2*m+1
    values = [[(0, int(t>m), 1)[(t+j)%3] for t in range(n+1)] for j in range(3)]
    scores = [0, 0, 0]
    for j, v in enumerate(values):
        ds = {v[t]-3*v[t+1]+3*v[t+2]-v[t+3] for t in range(n-2)}
        assert all(a%2 == 0 or a%3 == 0 for a in ds)
        assert math.gcd(*ds) == 1
        c = 1
        for t, bit in enumerate(v):
            scores[j] += c*(n-2*t)*(1-2*bit)
            c, rem = divmod(c*(n-t), t+1)
            assert rem == 0
        assert c == 0
    assert sum(scores) == 2*n*math.comb(2*m,m)
    assert min(scores) > 44*(1<<n)
    print(f"n={n}: exact level-one sign masses, lower endpoints in millionths:")
    print("  ", [s*10**6 // (1<<n) for s in scores], "(each interval has width one millionth)")


majority_test(132**2)
