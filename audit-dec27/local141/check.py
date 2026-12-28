"""Exhaust all local systems of the five-variable lower example at level two."""
from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Each clause excludes precisely one pair on its scope. Variables x, y, z, u, v.
forbidden = {(0,1):(1,0), (1,2):(1,0), (0,2):(1,1),
             (0,3):(0,0), (3,4):(1,0), (0,4):(0,1)}
B = (0,1)
X = range(5)
pairs = list(combinations(X, 2))
square = set(product(B,repeat=2))
support = {p: square - {forbidden.get(p)} for p in pairs}
assert all(any((x[i],x[j]) not in support[i,j] for i,j in pairs)
           for x in product(B,repeat=5))

def majority(u):
    return int(sum(u) >= 2)

for edge in support.values():
    for rows in product(edge,repeat=3):
        assert tuple(map(majority,zip(*rows))) in edge

start = [()] + [((i,a),) for i in X for a in B]
start += [((i,a),(j,b)) for i,j in pairs for a,b in sorted(support[i,j])]
assert len(start) == 45

def build(target):
    # Choose positions on all singleton scopes extending the target.
    x = [dict(target).get(i,0) for i in X]
    mu = {():1}
    for i in X:
        for a in B:
            mu[(i,a),] = int(x[i]==a)
    for i,j in pairs:
        a,b = x[i],x[j]
        # Replace an unavailable point by the other three corners, with signs.
        missing = (a,b) not in support[i,j]
        for c,d in square:
            if not missing:
                m = int((c,d)==(a,b))
            else:
                m = (0,1,-1)[int(a!=c)+int(b!=d)]
            mu[(i,c),(j,d)] = m
    return mu

def verify(target,mu):
    assert mu[target] == 1
    for y in mu:
        if y not in start:
            assert mu[y] == 0
        if tuple(dict(y)) == tuple(dict(target)):
            assert mu[y] == (y == target)
        if len(y) < 2:
            for i in set(X) - dict(y).keys():
                assert mu[y] == sum(mu[tuple(sorted(y+((i,a),)))] for a in B)

counts = Counter()
for z in start:
    t = build(z)
    verify(z,t)
    counts.update(t.values())
assert set(counts) == {-1,0,1}
print("Six clauses, majority preserves all pair supports, 0 solutions among 32 assignments.")
print("All 45 targets have integer fixing tables. Coefficient counts:",sorted(counts.items()))
