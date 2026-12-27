"""Finite tests for the simultaneous minimum in Note 199. Standard Python 3."""
from collections import defaultdict
from itertools import product
from math import prod

if not __debug__:
    raise SystemExit("Assertions are needed for this replay.")


def check(n, alphabet, values):
    points = list(product(range(alphabet), repeat=n))
    tables = list(product(range(values), repeat=len(points)))
    supports = [[i for i in range(alphabet) if mask >> i & 1]
                for mask in range(1, 1 << alphabet)]
    fibers = []
    for mask in range(1 << n):
        groups = defaultdict(list)
        for j, point in enumerate(points):
            outside = tuple(x for i, x in enumerate(point) if not (mask >> i & 1))
            groups[outside].append(j)
        fibers.extend(groups.values())

    tested = families = vectors = nonminimal = 0
    for supp in product(supports, repeat=n):
        # Strictly positive but nonuniform weights on the chosen support.
        weights = [prod((1 + x) if x in s else 0 for s, x in zip(supp, point))
                   for point in points]
        live = [i for i, w in enumerate(weights) if w]
        fallback = [points.index(tuple(x if x in s else s[0] for s, x in zip(supp, point)))
                    for point in points]

        # For each mask the total of its fiber weights is the same denominator.
        active_fibers = [(inds, sum(weights[i] for i in inds)) for inds in fibers
                         if any(weights[i] for i in inds)]

        def projection(t, essential):
            out = [0] * (values * (1 << n))
            for inds, mass in active_fibers:
                i = inds[0]
                # On this full Cartesian grid, coordinates varying anywhere
                # in a fiber recover exactly its mask.
                mask = sum(1 << k for k in range(n)
                           if any(points[i][k] != points[j][k] for j in inds))
                for b in {t[j] for j in inds if not essential or weights[j]}:
                    out[values * mask + b] += mass
            return tuple(out)

        groups = defaultdict(list)
        for t in tables:
            groups[tuple(t[i] for i in live)].append(t)
        families += len(groups)
        for family in groups.values():
            essential = projection(family[0], True)
            actual = {t: projection(t, False) for t in family}
            # Minimize each event independently over every representative.
            minimum = tuple(map(min, zip(*actual.values())))
            assert minimum == essential
            # Then require a single representative to attain them all.
            g = tuple(family[0][j] for j in fallback)
            assert actual[g] == minimum
            assert all(projection(t, True) == essential for t in family)
            nonminimal += sum(vec != minimum for vec in actual.values())
            tested += len(family)
            vectors += len(essential)
    print(f'{n} factors of size {alphabet}, {values} values: {tested} tables with supports, '
          f'{families} classes, {vectors} minima, {nonminimal} nonminimal tables')
    return tested, families, vectors, nonminimal


if __name__ == '__main__':
    runs = [check(*case) for case in [(1,2,2), (2,2,2), (3,2,2), (2,2,3), (2,3,2)]]
    print('Totals:', *map(sum, zip(*runs)))
