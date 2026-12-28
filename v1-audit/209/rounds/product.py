"""Exact Boolean tables for the later-step admissibility comparison."""
from fractions import Fraction
from math import prod


def subsets(bits):
    x = bits
    while True:
        yield x
        if x == 0:
            break
        x = (x - 1) & bits


def check(k, b, r):
    ell = k * b
    a, h = min(r, 3 * ell), min(r, k)
    times = []

    def group(count, life):
        block = ((1 << count) - 1) << len(times)
        times.extend([life] * count)
        return block

    X = group(ell, 2 * b)
    freed = group(r, b)
    Y = ((1 << h) - 1) << ell
    H = ((1 << a) - 1) << ell
    Z = group(k - 1, 0)
    for t in range(1, b):
        Z |= group(k, t)
    R = group(2 * ell + 2, 0)
    n = len(times)
    assert n <= 18
    cube = range(1 << n)
    live = [sum(1 << i for i, t in enumerate(times) if t >= c)
            for c in range(2 * b + 2)]
    vals = [int(not x & H) + int(not x & Z) *
            (int(x & X == X) * (1 + int(x & Y == Y)) + int(x & R == R))
            for x in cube]
    assert vals[0] == 1 and set(vals) <= {0, 1, 2, 3}

    # Recover all multilinear coefficients by finite differences.
    coef = vals.copy()
    for i in range(n):
        bit = 1 << i
        for x in cube:
            if x & bit:
                coef[x] -= coef[x ^ bit]
    poly = {t: c for t, c in enumerate(coef) if c}
    assert max(t.bit_count() for t in poly) == 3 * ell + 1

    def top(w, t):
        return min((w & live[c]).bit_count() + k * (c - 1)
                   for c in range(t + 1, len(live)))

    S = X | Z | Y
    assert S in poly and top(S, 0) == 2 * ell - k + h
    assert S.bit_count() == top(S, 0) + k - 1
    assert S.bit_count() + top(S, 0) == max(t.bit_count() + top(t, 0) for t in poly)
    wide = {x for x in cube if not x & H or not x & Z}
    narrow = {x for x in cube if not x & Z}
    # Cache truth sets for nonzero mixed derivatives.
    deriv = {}

    def evaluate(w):
        if w not in deriv:
            row = [(t ^ w, c) for t, c in poly.items() if t & w == w]
            assert row
            vals = [0] * len(cube)
            mask = len(cube) - 1
            for mon, coeff in row:
                for x in subsets(mask ^ mon):
                    vals[x | mon] += coeff
            deriv[w] = max(m.bit_count() for m, _ in row), {x for x in cube if vals[x]}
        return deriv[w]

    paper, loose = [], []
    for t in range(1, 2 * b + 1):
        free = live[t] ^ live[t + 1]
        # Zero derivatives can contribute neither degree nor hits.
        ws = {w for m in poly for w in subsets(m & live[t + 1])}
        rows = [(top(w, t), *evaluate(w)) for w in ws]
        best = max(y for y, _, _ in rows)
        p = l = Fraction(1)
        for guess in range(best - 2 * k * t + 1, best + 1):
            sets = [(degree, hits) for score, degree, hits in rows if score >= guess]
            B = set().union(*(hits for _, hits in sets))
            growth = Fraction(len({x & ~free for x in B}) << free.bit_count(), len(B))
            ok = max(degree for degree, _ in sets) <= 3 * k * t
            if ok:
                p = max(p, growth)
            # At t < b this is only an upper bound until it matches p.
            l = max(l, growth)
            if t == b:
                assert ok == (guess > ell)
                assert B == (narrow if ok else wide)
                # Wide is supported by H+Z, degree max(a,ell-1) <= 3*ell.
            if t > b:
                assert ok
        if t < b:
            assert p == l == 2 ** k
        paper.append(p)
        loose.append(l)
    ratio = Fraction(2 ** a, 1 + Fraction(2 ** a - 1, 2 ** (ell - 1)))
    assert paper[b - 1] == 1 and loose[b - 1] == ratio
    assert prod(loose) / prod(paper) == ratio
    print(f'k={k} b={b} r={r} vertices={len(cube)} step={ratio} '
          f'paper product={prod(paper)} Lean product={prod(loose)}')


if __name__ == '__main__':
    for params in [(1, 1, 3), (1, 2, 1), (1, 2, 6), (1, 2, 7),
                   (1, 3, 4), (1, 4, 1), (2, 1, 6), (2, 2, 1)]:
        check(*params)
