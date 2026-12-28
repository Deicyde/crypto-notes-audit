"""Exact tests on laws with denominator four. All costs scaled by four."""
from functools import lru_cache
from itertools import combinations, product
from collections import Counter

rows = range(4)
laws = {K: [p for p in product(range(4//K+1), repeat=4) if sum(p) == 4] for K in (1, 2, 4)}
masks = [sum(1 << i for i in ij) for ij in combinations(rows, 2)]
bits = [tuple((column >> i) & 1 for i in rows) for column in range(16)]
distance = [[abs(sum(p[i]*col[i] for i in rows)-2) for col in bits] for p in laws[2]]

@lru_cache(None)
def criterion(d):
    for K in (1,2,4):
        # Swap the names of 0 and 1 separately in each column to make 0
        # the more likely bit. This permutes the events bijectively. Test
        # every event on the eight pairs and every capped second law.
        exact = 0
        for q in laws[K]:
            delta = tuple(q[i]*v for i in rows for v in (d[i],-d[i]))
            best = max(abs(sum(delta[i] for i in event)) for event in events)
            assert best == sum(q[i]*d[i] for i in rows)
            exact = max(exact,best)
        assert exact == (4//K) * sum(sorted(d,reverse=True)[:K])
        assert sum(4*v > exact for v in d) < K

@lru_cache(None)
def cover(family):
    if any(B.bit_count() > 2 for B in family):
        return None
    for t in range(1,7):
        if any(all(any(B & ~C == 0 for C in choices) for B in family)
               for choices in combinations(masks,t)):
            return t
    raise AssertionError(family)

events = [tuple(i for i in range(8) if E & (1 << i)) for E in range(256)]
counts = Counter()
for table in product(range(16),repeat=4):
    required = set()
    for costs in distance:
        d = tuple(costs[col] for col in table)
        criterion(d)
        required.add(sum(1 << i for i in rows if d[i] > 1))
    size = cover(frozenset(required))
    if size is not None:
        assert size >= 2**((2-1)*(2-1))
    counts[size] += 1
print('binary tables', sum(counts.values()), 'first laws', len(distance), 'second laws', sum(map(len,laws.values())))
print('distance vectors', criterion.cache_info().currsize, 'maximizations', 3*criterion.cache_info().currsize)
print('minimum cover sizes', sorted((k,v) for k,v in counts.items() if k is not None))
print('no cover', counts[None])
# Eight rows, each an even-parity word of length four. Name any pair of
# columns and one pair of rows agrees exactly there. Only flat laws here.
code = [x for x in range(16) if x.bit_count()%2 == 0]
bad = frozenset((~(x^y)) & 15 for x,y in combinations(code,2))
assert bad == frozenset([0]+masks)
assert cover(bad) == 6
print('even parity, flat sources only', len(code), 'rows, minimum', cover(bad), 'sets')
