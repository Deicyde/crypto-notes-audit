"""Independent enumeration of products, their projected cells, and direct factors."""
from collections import Counter
from itertools import product


def partitions(n):
    def rest(p):
        if len(p) == n:
            yield p
        else:
            for v in range(max(p)+2):
                yield from rest(p+(v,))
    return list(rest((0,)))


def plus(A, B):
    return {x ^ y for x in A for y in B}


def basis(H):
    span = {0}
    for x in sorted(H):
        if x not in span:
            yield x
            span = plus(span, {0, x})
    assert span == H


def section(C, H, U):
    return plus({min(x ^ h for h in H) for x in C}, U)


def check(v, w):
    G = range(len(v))
    products = []
    for x in G:
        A = {a for a in G if v[a] == v[x]}
        B = {b for b in G if w[x ^ b] == w[x]}
        if any(v[a^b] != v[x^b] or w[a^b] != w[a] for a in A for b in B):
            return None
        products.append((A, B))
    seen = {}
    for x, (A, B) in enumerate(products):
        multiplicity = Counter(a^b for a in A for b in B)
        cell = frozenset(multiplicity)
        assert x in cell and all(cell == other or not cell & other for other in seen)
        H = {h for h in G if plus(A,{h}) == A and plus(B,{h}) == B}
        assert set(multiplicity.values()) == {len(H)}
        shape = len(A), len(B), len(H)
        assert seen.setdefault(cell, shape) == shape
        U = V = {0}
        for i, h in enumerate(basis(H)):
            if i % 2:
                U = plus(U,{0,h})
            else:
                V = plus(V,{0,h})
        assert len(U & V) == 1 and plus(U,V) == H
        C, D = section(A,H,U), section(B,H,V)
        assert C <= A and D <= B and plus(C,D) == cell
        assert len(C)*len(D) == len(cell)
        for r in range(len(v).bit_length()):
            if min(len(A),len(B)) >= 1 << (2*r):
                assert min(len(C),len(D)) >= 1 << r
    assert sum(map(len,seen)) == len(v)
    return list(seen.values())


def count(title, views):
    accepted = cells = repeated = 0
    for v,w in product(views,repeat=2):
        result = check(v,w)
        if result is None:
            continue
        accepted += 1
        cells += len(result)
        repeated += sum(h > 1 for a,b,h in result)
    print(title, len(views)**2, 'view pairs,', accepted, 'combinable,', cells,
          'cells,', repeated, 'with repeated sums')


count('2 bits, arbitrary labels:',partitions(4))
count('3 bits, Boolean labels up to inversion:',[(0,)+p for p in product((0,1), repeat=7)])
G=range(64)
# Both views reveal parity. The period space has odd dimension 5.
parity=tuple(x.bit_count() % 2 for x in G)
assert check(parity,parity) == [(32,32,32)]*2
print('6 bits, shared parity: 2 cells of 32, 32 representations per sum, direct sides 4 and 8')
