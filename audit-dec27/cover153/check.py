"""Finite, independent tests of the two extremal width statements."""
from itertools import product, combinations
from math import comb


def monochrome(J):
    shares = list(product(range(1 << J), range(J)))
    def gadget(a, b):
        return ((a[0] >> b[1]) ^ (b[0] >> a[1])) & 1
    for bit in (0, 1):
        total = sum(gadget(x, y) == bit for x in shares for y in shares)
        areas = []
        for i in range(1, len(shares)+1):
            for rows in combinations(shares, i):
                cols = sum(all(gadget(x, y) == bit for x in rows) for y in shares)
                areas.append(i*cols)
        assert max(areas)*2*J*J == total
        print(f'J={J} bit={bit} row sets={len(areas)} conditional pairs={total} max area={max(areas)}')


def narrow(v, clauses, width):
    # Generate all permissible lines and saturate. Each represented clause
    # is non-tautological with one literal per used variable.
    lines = [frozenset((i, c) for i, c in enumerate(p) if c != -1)
             for p in product((-1, 0, 1), repeat=v)]
    lines = [C for C in lines if len(C) <= width]
    seen = {C for C in lines if any(A <= C for A in clauses)}
    while True:
        old = len(seen)
        for C in lines:
            if C in seen:
                continue
            if any(all(any(A <= (C | {(i, b)}) for A in seen) for b in (0, 1))
                   for i in range(v)):
                seen.add(C)
        if len(seen) == old:
            return frozenset() in seen


def two_names():
    clauses = [frozenset((i, c) for i, c in enumerate(p) if c != -1)
               for p in product((-1, 0, 1), repeat=2)]
    counts = [0, 0, 0]
    for mask in range(1 << len(clauses)):
        F = [C for i, C in enumerate(clauses) if mask >> i & 1]
        minimum = [min([len(C) for C in F if all(x[i] != b for i, b in C)] + [3])
                   for x in product((0, 1), repeat=2)]
        assert narrow(2, F, 1) == (max(minimum) <= 1)
        assert narrow(2, F, 2) == (max(minimum) <= 2)
        counts[max(0, max(minimum)-1)] += 1
    print(f'v=2 families={sum(counts)} width<=1, width=2, satisfiable={counts}')


def rigidity(k):
    v = 2*k-1
    mask = (1 << v)-1
    supports = [s for s in range(1 << v) if s.bit_count() == k]
    vertices = {x for x in range(1 << v) if x.bit_count() in (k-1, k)}
    forced = {(x, x if x.bit_count() == k else x ^ mask) for x in vertices}
    edges = {(x, x ^ (1 << i)) for x, D in forced for i in range(v) if D >> i & 1}
    assert len(edges) == 2*k*comb(v,k)
    assert all((y,x) in edges for x,y in edges)
    assert all((x ^ (1 << i), (D ^ mask) | (1 << i)) in forced
               for x, D in forced for i in range(v) if D >> i & 1)
    reached = {min(vertices)}
    while True:
        new = reached | {y for x,y in edges if x in reached}
        if new == reached:
            break
        reached = new
    assert reached == vertices
    # Each pair (s,b) names the subcube (x & s) = b on which the clause is false.
    allowed = set()
    for s in range(1 << v):
        if s.bit_count() > k:
            continue
        b = s
        while True:
            if all(D & s == D for x,D in forced if x & s == b):
                allowed.add((s,b))
            if not b:
                break
            b = (b-1) & s
    assert allowed == {(s, b) for s in supports for b in (0, s)}
    assert all(any(x & s == b for s,b in allowed) for x in range(1 << v))
    print(f'v={v} balanced vertices={len(vertices)} edges={len(edges)//2} allowed clauses={len(allowed)}')


if __name__ == '__main__':
    two_names()
    for length in (1, 2):
        monochrome(length)
    for half in (3, 4, 5):
        rigidity(half)
