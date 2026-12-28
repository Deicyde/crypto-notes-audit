"""Check both directions of the exchange argument over F3, then a mixed group."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product


def sums(A, q):
    S = {(0, 0)}
    for x, y in A:
        S |= {((a + x) % q, (b + y) % 3) for a, b in S}
    return S


@lru_cache(None)
def coeff(A):
    if not A:
        return (1,) + (0,)*8
    x, y = A[-1]
    f = coeff(A[:-1])
    return tuple((f[3*((u-x) % 3)+(v-y) % 3] - f[3*u+v]) % 3 for u, v in plane)


plane = list(product(range(3), repeat=2))
letters = [(0, 1), (1, 0), (1, 1), (1, 2)]
points = set(plane)
assert points - sums(letters, 3) == {(0, 2)}
assert all(len(sums(letters[:i]+letters[i+1:], 3)) < 9 for i in range(4))


def good(n):
    return [a for a in combinations_with_replacement(letters, n) if any(coeff(a))]


counts = Counter()
for a, b in product(good(3), good(2)):
    # At least two entries outside each line.
    if max(Counter(a+b).values()) > 3:
        continue
    assert sums(a+b, 3) == points
    if any(any(coeff(a+(t,))) for t in b):
        counts['one'] += 1
    else:
        assert any(any(coeff(b+t)) for t in combinations(a, 2))
        counts['two'] += 1
assert all(counts[k] > 0 for k in ('one', 'two'))
print('C3 x C3 normalized 3+2 pairs by transfer size', dict(counts))

# Each proper subgroup of C9 x C3 has at most two generators.
G = list(product(range(9), range(3)))
subs = {frozenset(((a*i+b*j) % 9, (c*i+d*j) % 3)
                  for i, j in product(range(9), repeat=2))
        for (a, c), (b, d) in product(G, repeat=2)}
for extra in (0, 1, 3):
    A = letters + [(1, 0)]*extra + [(3, 0)]*12
    missing = sorted(set(G)-sums(A, 9))
    assert missing == ([(i, 2) for i in (0, 3, 6)] if not extra else [])
    slack = {}
    for h in subs:
        if len(h) == 27:
            continue
        d = {1: 10, 3: (4 if (3, 0) in h else 8), 9: 2}[len(h)]
        count = sum(a not in h for a in A)
        slack[d] = min(slack.get(d, 100), count-max(2, 2*d-3))
        if extra == 3:
            assert count >= 2*d-1
    assert slack[10] == slack[4] == extra-1 and min(slack.values()) == min(1, extra-1)
    # Any ten positions include three copies of the same element of order three.
    assert 10 - (len(letters) + extra) >= 3
    print('C9 x C3', len(A), 'positions,', len(subs)-1, 'proper subgroups,',
          'minimum slack by d', sorted(slack.items()), 'missing', missing)
