"""Check coefficient collisions and the support bound in Terms.md."""
from itertools import product
from math import prod


def specialize(f, n):
    # f is the canonical finite set at arity d+1.
    totals = {}
    for c, (k, *tail) in f:
        e = tuple(tail)
        totals[e] = totals.get(e, 0) + c * n**k
    return frozenset((c, e) for e, c in totals.items() if c)


def value(f, point):
    return sum(c * prod(x**k for x, k in zip(point, e, strict=True)) for c, e in f)


def support_cutoff(f):
    rows = {}
    for c, (k, *tail) in f:
        rows.setdefault(tuple(tail), {})[k] = c
    bound = 1 + max((sum(abs(c) for k, c in row.items() if k < max(row))
                     for row in rows.values()), default=0)
    signs = {e: row[max(row)] > 0 for e, row in rows.items()}
    return bound, signs


def check(d, exps):
    grids = list(product(range(3), repeat=d))
    count = trials = stable = 0
    for coeffs in product(range(-2, 3), repeat=len(exps)):
        f = frozenset((c, e) for c, e in zip(coeffs, exps, strict=True) if c)
        cutoff, signs = support_cutoff(f)
        count += 1
        for n in range(7):
            g = specialize(f, n)
            assert len(g) == len({e for _, e in g})
            assert all(c and len(e) == d for c, e in g)
            if n >= cutoff:
                assert {e: c > 0 for c, e in g} == signs
                stable += 1
            for x in grids:
                assert value(g, x) == value(f, (n,) + x)
                trials += 1
    print(f'd={d} polynomials={count} evaluations={trials} stable support checks={stable}')


if __name__ == '__main__':
    check(0, [(k,) for k in range(3)])
    check(1, list(product(range(3), range(2))))
    check(2, [(k, i, j) for k in range(2) for i, j in [(0, 0), (1, 0), (0, 1)]])
    for c in (-2, -1):
        f = {(1, (0,)), (1, (1,)), (c, (2,))}
        actual = value(specialize(f, 1), ())
        premature = value({(a, ()) for a, _ in f}, ())
        assert (actual == 0) != (premature == 0)
        print(f'1 + T + ({c}) T^2 at T=1 gives {actual}, premature deduplication gives {premature}')
