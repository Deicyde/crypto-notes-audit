"""Independent finite checks of the orbit bound. Run with Python 3.9 or later."""
from sys import argv
from itertools import product
from math import gcd, prod


def subgroups(table):
    """Generate every subgroup, adjoining one new element at each step."""
    identity = frozenset([0])
    found = {identity}
    pending = [identity]
    while pending:
        H = pending.pop()
        yield H
        seen = set(H)
        for x in range(len(table)):
            if x in seen:
                continue
            # One extension per right coset of H.
            seen.update(table[h][x] for h in H)
            gens = list(H) + [x]
            closure = set(H)
            fringe = [x]
            closure.add(x)
            while fringe:
                row = table[fringe.pop()]
                for g in gens:
                    y = row[g]
                    if y not in closure:
                        closure.add(y)
                        fringe.append(y)
            new = frozenset(closure)
            if new not in found:
                pending.append(new)
                found.add(new)


def finite_group(q, vectors):
    """Face commutators are the given vectors in the central Z/q-module."""
    f, r = len(vectors), len(vectors[0])
    elements = list(product(range(q), repeat=2*f + r))
    index = {x: i for i, x in enumerate(elements)}

    def multiply(x, y):
        z = list(map(sum, zip(x, y)))
        for i, v in enumerate(vectors):
            for j, c in enumerate(v):
                z[2*f + j] += x[i] * y[f+i] * c
        return index[tuple(t % q for t in z)]

    table = [[multiply(x, y) for y in elements] for x in elements]
    best, expected = {}, {}
    count, strict, uneven = 0, 0, 0
    for K in subgroups(table):
        count += 1
        D = {elements[i][:2*f] for i in K}
        C0 = frozenset(elements[i][2*f:] for i in K if not any(elements[i][:2*f]))
        d = tuple(next(t for t in range(1, q+1) if tuple(t*x % q for x in z) in C0)
                  for z in vectors)
        S = {x[:f] for x in D}
        T = {x[f:] for x in D if not any(x[:f])}
        assert len(K) == len(C0) * len(S) * len(T)
        indices = []
        for i in range(f):
            U = {x[i] for x in S if not any(x[:i])}
            V = {x[i] for x in T if not any(x[i+1:])}
            u, v = gcd(q, *U), gcd(q, *V)
            assert u * v % d[i] == 0
            indices.append(u*v)
        assert prod(indices)*len(S)*len(T) == q**(2*f)
        lower = q**r // len(C0) * prod(d)
        actual = len(elements) // len(K)
        assert actual % lower == 0
        strict += int(actual > lower)
        uneven += int(len(set(t for t in d if t > 1)) > 1)
        best[C0] = min(best.get(C0, actual), actual)
        expected[C0] = lower
    assert best == expected
    print(f"q={q} face images={vectors} order={len(table)} subgroups={count} "
          f"strict={strict} unequal nontrivial orders={uneven} "
          f"central intersections with exact minima={len(best)}")


def boundary_line(q, m, ell):
    """Act on tuples of local unknowns of m consecutive edges along the box."""
    # Each edge meets two faces, neither touching another edge of the line.
    # Orient the two incident faces to give coefficient +1 at this edge.
    base = [(r, z) for r in product(range(q), repeat=2*m)
            for z in product(range(q), repeat=m) if sum(z) % ell == 0]
    # For all q, the changes in the z offsets are arbitrary independently:
    # translate by multiples of the first incident face boundary at each edge.
    # Labels are permuted by b, so only b modulo ell matters for the result.
    seen = set()
    for a in product(range(ell), repeat=2*m):
        for b in product(range(ell), repeat=2*m):
            for t in range(ell):
                def act(r, z):
                    r1 = tuple((x+y) % q for x, y in zip(r, b))
                    z1 = tuple((v + (t if i == 0 else 0) + a[2*i]*r[2*i] +
                                a[2*i+1]*r[2*i+1]) % q for i,v in enumerate(z))
                    return r1, z1
                seen.add(frozenset(act(*x) for x in base))
    assert len(seen) == ell**(2*m+1)
    print(f"edge line m={m} q={q} prime={ell} moved faces={2*m} "
          f"tuples per object={len(base)} orbit={len(seen)}")


if __name__ == '__main__':
    for q, vectors in [(2, [(1, 0), (0, 1)]), (2, [(1,), (1,), (1,)]),
                       (3, [(1,), (1,)]), (4, [(1,)]), (6, [(1,)])]:
        finite_group(q, vectors)
    if '--extended' in argv:
        finite_group(4, [(1,), (2,)])
    for q, m, ell in [(2, 1, 2), (2, 2, 2), (3, 1, 3), (4, 1, 2), (6, 1, 2)]:
        boundary_line(q, m, ell)
