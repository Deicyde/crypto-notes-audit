"""Exact crossing tests and starting bases. Python 3.10+, standard library."""
from itertools import combinations, product
from math import factorial
from functools import reduce
from operator import or_


def rank(rows):
    pivots = {}
    for x in rows:
        x = list(x)
        for i in range(len(x)):
            if not x[i]:
                continue
            if i not in pivots:
                pivots[i] = x
                break
            y = pivots[i]
            x = [y[i]*s-x[i]*t for s, t in zip(x, y)]
    return len(pivots)


def unit(n, i):
    return tuple(int(j == i) for j in range(n))


def arrangement(n, rows, w):
    forms = [unit(n, i) for i in range(n)] + rows
    assert len(forms) == len(w)
    E = set(range(len(forms)))
    subsets = [frozenset(s) for k in range(1, len(E)+1)
               for s in combinations(sorted(E), k)]
    r = {s: rank([forms[i] for i in sorted(s)]) for s in subsets}
    flats = [s for s in subsets if all(r[s|{j}] > r[s] for j in E-s)]
    bases = [s for s in subsets if len(s) == r[s] == n]
    starts = [tuple(int(j in B)-int(j < n) for j in sorted(E))
              for B in bases]
    positives = {s for s in flats if sum(w[i] for i in s) > 0}

    def test(start, steps):
        assert start in starts
        v = list(start)
        safe = set(flats)
        for i, d in steps:
            assert abs(d) == 1
            if d == 1:
                safe = {s for s in safe if i not in s or sum(v[j] for j in s)}
            v[i] += d
        assert tuple(v) == w
        return safe

    def lower(limit, want):
        # Even arbitrary detours cannot cover a positive flat from a
        # nonpositive start. Minimize the resulting necessary set cover.
        blocks = [{s for s in positives if sum(v[i] for i in s) > 0}
                  for v in starts if sum(v[n:]) <= limit]
        minimum = next(k for k in range(1, len(blocks)+1)
                       if any(set().union(*a) == positives
                              for a in combinations(blocks, k)))
        assert minimum == want
    return flats, positives, starts, test, lower


def one_row(n):
    w = (-1,)*n + (n,)
    flats, pos, starts, test, lower = arrangement(n, [(1,)*n], w)
    assert len(pos) == 2**n - n - 1
    assert all(n in s and len(s) <= n-1 for s in pos)
    lower(n, n-1)
    safe = set()
    for i in range(n-1):
        v = tuple(-x for x in unit(n, i)) + (1,)
        rise = (n, 1)
        down = [(j, -1) for j in reversed(range(n)) if j != i]
        path = ([a for step in down for a in (step, rise)] if i == 0
                else [rise]*(n-1)+down)
        safe |= test(v, path)
    assert safe == set(flats)
    # Direct expansion in the quotient by the squares
    coeff = {0: 1}
    for _ in range(n):
        new = {}
        for x, c in coeff.items():
            for i in range(n):
                if x & (1 << i) == 0:
                    y = x | (1 << i)
                    new[y] = new.get(y, 0) + c
        coeff = new
    assert coeff == {2**n-1: factorial(n)}
    print('one row', n, 'flats', len(flats), 'positive', len(pos),
          'bases', len(starts), 'minimum', n-1, 'coefficient', factorial(n))


def triangle(inactive):
    n = 3 + inactive
    w = (-2,)*n + (2,)*3
    rows = [(1,-1,0), (0,1,-1), (-1,0,1)]
    flats, pos, starts, test, lower = arrangement(
        n, [r + (0,)*inactive for r in rows], w)
    lower(1, 3)
    lower(2, 2)
    for groups in [[(0,), (1,), (2,)], [(0,1), (2,)]]:
        safe = set()
        for g in groups:
            v = tuple(-int(i in g) for i in range(n))
            v += tuple(int(i in g) for i in range(3))
            down = [(i,-1) for i in range(n) for _ in range(v[i]+2)]
            up = [(i,1) for i in range(n,n+3) for _ in range(2-v[i])]
            safe |= test(v, down+up if g == (2,) else up+down)
        assert safe == set(flats)
    print('triangle inactive', inactive, 'flats', len(flats),
          'positive', len(pos), 'bases', len(starts), 'minima 3 2')


def odd_complete(t):
    # The extra vertex is 2t. Rotate the elementary cycle modulo 2t.
    def edge(a, b):
        return tuple(sorted((a,b)))
    E = set(combinations(range(2*t+1), 2))
    paths, star = [], []
    for j in range(t):
        p = [2*t] + [(j+z) % (2*t) for k in range(t) for z in (k,-k-1)]
        assert len(set(p)) == 2*t+1
        star.append(edge(*p[:2]))
        paths.append([edge(a,b) for a,b in zip(p[1:],p[2:]+[2*t])])
    parts = paths+[star]
    assert sum(map(len,parts)) == len(E) == t*(2*t+1)
    assert set().union(*parts) == E
    for P in parts:
        A = [[int(a in e)-int(b in e) for e in P] for a,b in P]
        assert rank(A) == len(P)
    assert (len(E)+2*t-1)//(2*t) == len(parts)


def hall_check():
    # All nonempty supports on two rows and three columns.
    count = valid = flat_fail = zero_option = 0
    for rows in product(range(1,8), repeat=2):
        for b in product((1,2), repeat=2):
            for c in product(range(3), repeat=3):
                count += 1
                def cap(I):
                    return sum(x for i,x in enumerate(c) if I >> i & 1)
                def demand(J):
                    return sum(x for j,x in enumerate(b) if J >> j & 1)
                def N(J):
                    return reduce(or_, (x for j,x in enumerate(rows) if J >> j & 1), 0)
                bad = [J for J in range(4) if demand(J) > cap(N(J))]
                exchange = True
                for I,J in product(range(8), range(4)):
                    if demand(J) <= cap(I):
                        continue
                    outside = N(J) & ~I
                    if not outside:
                        exchange = False
                    if not bad:
                        assert cap(outside) >= demand(J)-cap(I)
                        if outside.bit_count() > 1 and any(
                            outside >> i & 1 and not c[i] for i in range(3)):
                            zero_option += 1
                assert exchange == (not bad)
                if bad:
                    I = N(bad[0])
                    J = sum(1 << j for j,row in enumerate(rows) if row & ~I == 0)
                    assert demand(J) > cap(I) and N(J) & ~I == 0
                    flat_fail += 1
                else:
                    valid += 1
    print('Hall inputs', count, 'valid', valid, 'obstructing coordinate flats',
          flat_fail, 'valid input/set pairs permitting a zero-capacity exchange', zero_option)


if __name__ == '__main__':
    hall_check()
    for n in range(2,10):
        one_row(n)
    for k in [0,3]:
        triangle(k)
    for t in range(2,26):
        odd_complete(t)
    print('Complete graphs on odd orders 5 to 51, all proposed principal minors full rank')
