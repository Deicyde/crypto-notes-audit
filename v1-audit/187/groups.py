"""Check pivot sampling and truncation on small cyclic and XOR groups."""
from collections import Counter
from itertools import combinations, product
from math import comb

def check(n, bits, xor):
    m = 1 << bits
    values = range(m)
    indices = list(range(n))
    pairs = list(combinations(indices[1:], 2))
    triples = list(combinations(indices, 3))
    def target(x, y):
        return (x ^ y) if xor else (-x - y) % m

    # Count the planted measure using every designation of a pivot.
    counts = Counter()
    for i in indices:
        others = [j for j in indices if j != i]
        for row in product(values, repeat=n-1):
            z = dict(zip(others, row))
            for j,k in combinations(others, 2):
                z[i] = target(z[j], z[k])
                counts[tuple(z[l] for l in indices)] += 1
    assert sum(counts.values()) == 3*comb(n,3)*m**(n-1)
    for row in product(values, repeat=n):
        hits = sum(row[i] == target(row[j],row[k]) for i,j,k in triples)
        assert counts[row] == 3*hits
    # All d=2 adaptive acceptance sets, plus short branches.
    universe = set(values)
    cells = [{x for x in values if x >> b & 1} for b in range(bits)]
    choices = [universe,set()] + cells + [universe-c for c in cells]
    sets = {frozenset((a & c) | (b - c)) for c,a,b in product(cells,choices,choices)}
    # Includes any truncated event "accept or reach probe 2".
    hist = Counter()
    worst = 0
    for rest in product(values, repeat=n-1):
        row = (None,)+rest
        targets = [target(row[j],row[k]) for j,k in pairs]
        hist.update(combinations(enumerate(targets),2))
        worst += max(abs(m*sum(v in s for v in targets)-len(pairs)*len(s)) for s in sets)
    for (i,j),(x,y) in product(combinations(range(len(pairs)),2),product(values,repeat=2)):
        assert hist[((i,x),(j,y))] == m**(n-3)
    denom = m**n * len(pairs)
    assert worst**2 * len(pairs) <= denom**2 * (1<<2) * comb(bits,2)
    print('XOR' if xor else 'cyclic', 'n', n, 'M', m, 'lists', m**n,
          'sets',len(sets),'mean max discrepancy',str(worst)+'/'+str(denom))

for xor in [False,True]:
    check(4,3,xor)
    check(5,2,xor)
