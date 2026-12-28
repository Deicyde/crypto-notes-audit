"""Exact census of the two promised families on small connected multigraphs."""
from itertools import product
from collections import Counter

def check(name, v, edges, alphabet):
    cross = [e for e in edges if e[0] != e[1]]
    r = len(cross)
    incident = [tuple(i for i,e in enumerate(cross) if u in e) for u in range(v)]
    pairs = [(u, a) for u in range(v) for a in product(range(alphabet), repeat=len(incident[u]))]
    number = {t:i for i, t in enumerate(pairs)}
    def bit(u, addr, rhs):
        return 1 << (2 * number[u, addr] + rhs)
    columns = Counter()
    for y in range(1 << (r*alphabet)):
        mask = 0
        for u, addr in pairs:
            rhs = sum((y >> (alphabet*i + j)) & 1 for i, j in zip(incident[u], addr)) % 2
            mask |= bit(u, addr, rhs)
        columns[mask] += 1
    assert len(columns) == 2**(r*(alphabet-1) + v - 1)
    assert set(columns.values()) == {2**(r-v+1)}
    assert all(y.bit_count() == len(pairs) for y in columns)
    for mask in columns:
        assert all(((mask >> (2*i)) & 3) in (1,2) for i in range(len(pairs)))
    rows = set()
    for a in product(range(alphabet), repeat=r):
        sites = [tuple(a[e] for e in es) for es in incident]
        observed = set()
        for mask in columns:
            observed.add(sum(((mask & bit(u,site,1)) != 0) << u for u,site in enumerate(sites)))
        assert observed == {b for b in range(2**v) if b.bit_count()%2 == 0}
        for flips in range(2**r):
            b = 1
            for i,(u,w) in enumerate(cross):
                if (flips >> i) & 1:
                    b ^= (1 << u) | (1 << w)
            assert b not in observed and all(b ^ (1<<u) in observed for u in range(v))
            row = sum(bit(u,site,(b>>u)&1) for u,site in enumerate(sites))
            rows.add(row)
    assert len(rows) == alphabet**r * 2**(v-1)
    assert all(x.bit_count() == v for x in rows)
    assert all(x & ~y for x in rows for y in columns)
    print(f'{name}, R={alphabet}: {2*len(pairs)} retained bits, {len(rows)} minimal positives, '
          f'{len(columns)} maximal negatives, {next(iter(columns.values()))} crossing tables per negative')

check('single edge', 2, [(0,1)], 4)
check('parallel pair plus loop', 2, [(0,1),(0,1),(1,1)], 4)
check('triangle plus two loops', 3, [(0,1),(1,2),(2,0),(0,0),(2,2)], 4)
check('four-cycle', 4, [(0,1),(1,2),(2,3),(3,0)], 2)
check('complete on four vertices', 4, [(u,w) for u in range(4) for w in range(u)], 2)
