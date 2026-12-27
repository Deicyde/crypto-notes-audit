"""Exact integer checks of the packed seven-cycles and ordinary background."""
from collections import Counter
from itertools import combinations, product

CYCLE = [(0,0,0), (1,0,0), (1,1,0), (2,1,0), (2,1,1), (0,1,1), (0,0,1)]
EDGES = []
for i, x in enumerate(CYCLE):
    y = CYCLE[(i+1)%7]
    axis, = [j for j in range(3) if x[j] != y[j]]
    EDGES.append((i, axis))
    assert sum(all(z[j] == x[j] for j in range(3) if j != axis) for z in CYCLE) == 2
for axis, value in product(range(3), repeat=2):
    assert sum(x[axis] == value for x in CYCLE) <= 4
    assert sum(a != axis and CYCLE[i][axis] == value for i, a in EDGES) <= 3

def test(r):
    assert r % 8 == 0
    q = r//4
    # Integer masses are twice the actual masses. 'equal' uses a particular
    # rounding to 3 specials in half of the cycles and 4 in the other half.
    H = 7*q*q*(2*r-1)//2
    assert 3*q*q*r <= H <= r**3
    rows = {}
    equal = set()
    def add(x, mass=2, take=True):
        assert x not in rows and all(0 <= a < 2*r for a in x)
        rows[x] = mass
        if take:
            equal.add(x)
    skip = H
    for a, b, t in product(range(r), repeat=3):
        if skip:
            skip -= 1
        else:
            add((t, (t+a)%r, (t+b)%r))
    for i, j in product(range(q), repeat=2):
        block = (i, j, (i+j)%q)
        high = [tuple(r+3*a+c for a,c in zip(block, x)) for x in CYCLE]
        for s, x in enumerate(high):
            add(x, 1, s in (0,2,4) or (s == 6 and i%2 == 0))
        for s, axis in EDGES:
            for a in range(r-1):
                x = list(high[s])
                x[axis] = a
                add(tuple(x))
    assert len(rows) == r**3+7*q*q//2 and sum(rows.values()) == 2*r**3
    assert len(equal) == r**3
    checked = 0
    for j in range(4):
        for pins in combinations(range(3), j):
            weighted = Counter()
            rounded = Counter()
            for x, mass in rows.items():
                key = tuple(x[a] for a in pins)
                weighted[key] += mass
                if x in equal:
                    rounded[key] += 1
            assert max(weighted.values()) <= 2*r**(3-j)
            assert max(rounded.values())*(r-1)**j <= r**3
            if j == 2 and pins == (0,1):
                assert max(rounded.values()) == r+1
            checked += len(weighted)
    for d in (3,4,12,326,2048):
        # A permitted uniform subset cannot keep enough rows once every
        # one-dimensional line contains at most r members.
        num = 40*d*r-1
        den = 40*d
        assert len(rows)*r**(d-3)*den**(d-1) < (r+1)*num**(d-1)
        assert (r**3-q*q//2)*r**(d-3)*den**d < num**d
    print(f'r={r}: {q*q} cycles, {len(rows)} distinct triples, {checked} positive cylinders, '
          f'{len(equal)} equally weighted triples at denominator {r-1}')
for r in (8,16,24,32,48):
    test(r)
