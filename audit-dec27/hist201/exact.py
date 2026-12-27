"""Exact regular-graph moments and a finite repair of actual distance counts."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from random import Random


def moments(n):
    v = 1 << n
    size = 1 << n
    table = [[[0, 0] for _ in range(v + 1)] for _ in range(size)]
    for mask in range(1 << v):
        m = mask.bit_count()
        words = [i for i in range(v) if mask >> i & 1]
        counts = [0] * n
        for x, y in combinations(words, 2):
            counts[(x ^ y).bit_count() - 1] += 1
        totals = [0]
        for count in counts:
            totals += [a + count for a in totals]
        for u, x in enumerate(totals):
            table[u][m][0] += x
            table[u][m][1] += x * x
    tests = 0
    for u in range(size):
        degree = sum(comb(n, i + 1) for i in range(n) if u >> i & 1)
        p = Q(degree, v - 1)
        for m in range(2, v + 1):
            total, squares = table[u][m]
            mean = Q(total, comb(v, m))
            var = Q(squares, comb(v, m)) - mean**2
            assert mean == comb(m, 2) * p
            assert var == mean * (1 - p) * (v - m) * (v - m - 1) / ((v - 2) * (v - 3))
            assert 0 <= var <= mean
            tests += 1
    print(f"N={n}, all {1 << v} subsets, {tests} unions and sizes checked")


def rows(n, m, h):
    # Expand the polynomials in the definition, including the diagonal m.
    def k(j, w):
        return sum((-1)**i * comb(w, i) * comb(n-w, j-i) for i in range(j+1))
    for j in range(n+1):
        b = comb(n, j)
        row = [k(j, w) for w in range(n+1)]
        assert row[0] == b and max(map(abs, row)) == b
        yield Q(m*b + 2*sum(a*t for a,t in zip(h, row)), m*b)


def example(n, m):
    v, d, pivot = 1 << n, n//4, n//2
    # Include a pair at distance one and a pair at distance n.
    # The other words give a reproducible finite example, not a random trial.
    rng = Random(n)
    words = {0, 1, v-1}
    while len(words) < m:
        words.add(rng.getrandbits(n))
    x = [0]*(n+1)
    for a,b in combinations(sorted(words), 2):
        x[(a ^ b).bit_count()] += 1
    pairs = comb(m, 2)
    assert sum(x) == pairs and x[1] and x[n]
    mu = [Q(pairs * comb(n,w), v-1) for w in range(n+1)]
    valid = range(d, n+1)
    # At these finite parameters we verify the initial slack directly.
    den = sum(comb(n,w) for w in valid)
    h = [0]*(n+1)
    for w in valid:
        h[w] = pairs * comb(n,w) // den
    h[pivot] += pairs - sum(h)
    # Independent exact optimum via the capacity criterion.
    erased = sum(x[:d])
    margin = min(rows(n, m, x))
    assert margin >= Q(4*erased,m)
    prices = sorted((Q(i,x[w]), w) for w in valid if x[w]
                    for i in range(1,erased+1))
    optimum = prices[erased-1][0]
    assert sum((optimum.numerator*x[w]-1)//optimum.denominator
               for w in valid if x[w]) < erased
    assert sum((optimum.numerator*x[w])//optimum.denominator
               for w in valid) >= erased
    z = [0]*d + x[d:]
    for _, w in prices[:erased]:
        z[w] += 1
    assert sum(z) == pairs and min(rows(n,m,z)) >= 0
    assert max(Q(z[w]-x[w],x[w]) for w in valid if x[w]) == optimum
    assert Q(erased,pairs-erased) <= optimum <= Q(erased+n,pairs-erased)
    print(f"N={n} original row minimum={margin} required={Q(4*erased,m)} "
          f"optimal relative change={optimum}")
    initial = list(rows(n, m, h))
    assert min(initial) >= Q(1,2)
    rare = []
    for w in sorted(valid, key=mu.__getitem__):
        if sum(mu[t] for t in rare) + mu[w] > Q(m,128):
            break
        rare.append(w)
    dense = set(valid).difference(rare)
    assert pivot in dense and n in rare
    assert all(mu[w] > Q(m,128*n) for w in dense)
    old, new = (sum(a[w] for w in rare) for a in (h,x))
    assert old + new <= Q(m,16) and h[pivot] > new
    y = list(h)
    for w in rare:
        y[w] = x[w]
    y[pivot] += old - new
    assert min(y) >= 0 and sum(y) == pairs and sum(y[:d]) == 0
    assert all((x[w] == 0) == (y[w] == 0) for w in valid)
    assert y[n] == x[n] and y[n] > 0
    final = list(rows(n, m, y))
    assert min(final) >= Q(1,4)
    assert all(abs(a-b) <= Q(4*(old+new),m) for a,b in zip(initial,final))
    rel = max(Q(abs(y[w]-x[w]),x[w]) for w in dense)
    print(f"N={n} m={m} erased={sum(x[:d])} rare bins={len(rare)} "
          f"rare pairs={old}->{new} antipodal={x[n]} template change={rel} "
          f"dual rows >= 1/4: {len(final)}")


for bits in range(2,5):
    moments(bits)
for k in (10,11,12):
    example(8*k,1 << k)
