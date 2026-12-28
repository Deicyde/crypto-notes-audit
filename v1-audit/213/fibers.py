"""Count subsets by index for basis pools and every single deletion."""
from itertools import combinations, combinations_with_replacement, product
from math import gcd


def check(q, n):
    V = list(product(range(q), repeat=n))
    new = {v: [V.index(tuple((a + b) % q for a, b in zip(g, v))) for g in V] for v in V}
    units = [v for v in V if gcd(q, *v) == 1 and v <= tuple(-x % q for x in v)]
    first = tuple(sorted(tuple(int(i == j) for i in range(n)) for j in range(n)))

    def spans(B):
        if n == 1:
            return True
        if n == 2:
            (a, b), (c, d) = B
            return gcd(q, a*d - b*c) == 1
        assert (q, n) == (2, 3)
        return any(sum(bits) % 2 for bits in zip(*B))

    bases = [B for B in combinations(units, n) if spans(B)]
    assert first in bases
    d = n * (q - 1)
    minima = [2 ** (2*d)] * 2
    hits = [0, 0]
    checked = [0, 0]
    for tail in combinations_with_replacement(bases, 2*q - 3):
        pool = first + sum(tail, ())
        for skip in [None] + sorted(set(pool)):
            family = list(pool)
            if skip is not None:
                family.remove(skip)
            counts = [1] + [0]*(len(V)-1)
            for v in family:
                prev = counts.copy()
                for i, j in enumerate(new[v]):
                    counts[j] += prev[i]
            assert sum(counts) == 2**len(family)
            t = int(skip is not None)
            lower = 2**(d-t)
            assert min(counts) >= lower
            assert (min(counts) == lower) == (q == 2 or (q, n, t) == (3, 1, 1))
            minima[t] = min(minima[t], min(counts))
            hits[t] += counts.count(lower)
            checked[t] += 1
    print(f'q={q} n={n} pools={checked[0]} deletions={checked[1]} '
          f'minima={minima} lower={[2**d, 2**(d-1)]} equality_targets={hits}')


for q in (2, 3, 4, 5, 7, 8, 9):
    check(q, 1)
for q in (2, 3, 4):
    check(q, 2)
check(2, 3)
