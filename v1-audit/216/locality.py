"""Exact finite checks for Locality.md. Python 3.10 or later, standard library."""
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product

K, N = 241, 2**18
R = K + N
L = (-2, -1, 1, 2)
M = tuple(range(-5, 6))


def msg(l, a, b):
    if abs(l) == 2:
        return 5 * (l // 2)
    def score(s):
        return min(5, (l == s) + max(0, s*a) + max(0, s*b))
    return score(1) - score(-1)


def red(l, a, b, c):
    if abs(l) == 2:
        return l == 2
    return sum(x + msg(l, y, z) > 0 for x, y, z in
               [(a, b, c), (b, c, a), (c, a, b)]) >= 2


# Monotonicity includes the vertex label. Permutations need not agree at different vertices.
for fn, d in ((msg, 2), (red, 3)):
    values = {(l, *t): fn(l, *t) for l in L for t in product(M, repeat=d)}
    for x, y in values.items():
        if d == 2:
            assert -5 <= y <= 5
        assert all(values[(x[0], *t)] == y for t in permutations(x[1:]))
        for i, domain in enumerate((L,) + d*(M,)):
            if x[i] != domain[-1]:
                larger = domain[domain.index(x[i])+1]
                assert y <= values[x[:i] + (larger,) + x[i+1:]]
    print(fn.__name__, len(values), 'inputs checked')

# Compressed subtrees. side[t,l] is a message with t rounds remaining,
# root label l, and one child of each sign at every nonleaf.
side = {(0, l): 0 for l in (-1, 1)}
for t in range(1, K+1):
    for l in (-1, 1):
        side[t, l] = msg(l, side[t-1, -1], side[t-1, 1])
        assert side[t, l] == l
for d in range(K+1):
    for s in (-1, 1):
        if d == 0:
            result = red(s, side[K, 1], side[K, 1], side[K, -1])
        else:
            x = side[K-d+1, s]
            for j in range(d-1, 0, -1):
                x = msg(1, x, side[K-j, -1])
            result = red(1, x, side[K, 1], side[K, -1])
        assert result == (s == 1)
tau, theta, pin = Q(3, 64), -Q(319, 10000), Q(115, 64)
assert 0 < (1-tau**2)/2 < 1
assert -pin < -1-tau < -1+tau < theta-tau < theta < theta+tau < 1-tau < 1+tau < pin
print('label depths tested', K+1, 'field depths covered by 0 < tau beta^j <= tau', N)

# Tree vertices as tuples of successive edge letters. Walk forward except when
# canceling the preceding letter. Expand the union of recursive dependencies.
def step(v, i):
    return v[:-1] if v and v[-1] == i else v+(i,)


@cache
def branch(v, i, n):
    if not n:
        return frozenset()
    return frozenset([(v, i)]).union(*(branch(step(v, j), j, n-1)
                                        for j in range(3) if i != j))


def support(v, n, k):
    labels = {v}
    for _ in range(k):
        labels |= {step(w, i) for w in labels for i in range(3)}
    return {(w, None) for w in labels}.union(*(branch(step(w, i), i, n)
                                              for w in labels for i in range(3)))


tests = 0
for n in range(2, 6):
    for k in range(1, 5):
        r = n+k
        a = support((), n, k)
        assert len({v for v, _ in a}) == 3*2**r-2
        for d in range(2*r+3):
            b = support(tuple(j % 2 for j in range(d)), n, k)
            assert bool(a & b) == (d <= 2*r-2)
            assert bool({v for v, _ in a} & {v for v, _ in b}) == (d <= 2*r)
            tests += 1
        branch.cache_clear()
print('recursive tree support comparisons', tests)

# Independent model of the threshold trades. All increasing events on four
# fair bits. Fold the first two bits together in one fiber, then try every
# ordering of this fiber and the two singletons. A block of b bits has
# 2^b equally likely threshold cells, so integer counting suffices.
groups = (3, 4, 8)
points = range(16)
blocks = {g: [x for x in points if not x & ~g] for g in groups}
decks = {g: {x: sum(1 << y for y in points if (y ^ x) & ~g == 0)
             for x in points} for g in groups}


def depends(event, g):
    return any((event & mask) not in (0, mask) for mask in decks[g].values())


def trade(event, g):
    return sum(1 << x for x in points
               if blocks[g].index(x & g) < (event & decks[g][x]).bit_count())


uppers = [sum(1 << y for y in points if (y & x) == x) for x in points]
events = [e for e in range(1 << 16)
          if all(not ((e >> x) & 1) or e & uppers[x] == uppers[x] for x in points)]
assert len(events) == 168
pairs = 0
for order in permutations(groups):
    outputs = []
    for e in events:
        original = sum(g for g in groups if depends(e, g))
        f = e
        for g in order:
            f = trade(f, g)
        assert e.bit_count() == f.bit_count()
        assert original == sum(g for g in groups if depends(f, g))
        outputs.append((f, original))
    for f, a in outputs:
        for h, b in outputs:
            cov = 16*(f & h).bit_count() - f.bit_count()*h.bit_count()
            assert cov >= 0 and (cov > 0) == bool(a & b)
            pairs += 1
print('finite threshold model ordered pairs across six orders', pairs)
assert 4*R < 2**524999
print('actual radius', R, 'tree covariance through', 2*R-2, 'graph through', 2*R)
