"""Exact finite tests for Note 154. Python 3.10+, no numerical SDP solver."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import lcm


def partial(vertices):
    if not vertices:
        yield ()
        return
    v, *rest = vertices
    yield from partial(rest)
    for i, u in enumerate(rest):
        for more in partial(rest[:i] + rest[i+1:]):
            yield ((v, u),) + more


def mask(edges, index):
    return sum(1 << index[e] for e in edges)


def binary_polytopes(n):
    vertices = tuple(range(n))
    edges = list(combinations(vertices, 2))
    idx = {e: i for i, e in enumerate(edges)}
    all_edges = (1 << len(edges)) - 1
    big = 2 ** n
    den = lcm(*range(1, n, 2))
    terms = []
    full = []
    for matching in partial(vertices):
        chosen = mask(matching, idx)
        unused = sorted(set(vertices).difference(*matching))
        residual = mask(combinations(unused, 2), idx)
        per_edge = den // (len(unused) - 1) if unused else 0
        terms.append((chosen, residual, per_edge))
        if not unused:
            full.append(chosen)
    prices = range(1 << len(edges))
    for c in prices:
        optimum = min((w & c).bit_count() for w in full)
        best = min(big * den * (c & f).bit_count() + d * (c & r).bit_count()
                   for f, r, d in terms)
        assert best == den * optimum
    tests = 0
    for w in full:
        price = all_edges ^ w
        for f, r, d in terms:
            spend = big * den * (price & f).bit_count() + d * (price & r).bit_count()
            missing = (w & ~f).bit_count()
            assert 2 * den * missing <= 2 * den + 3 * spend
            assert (spend == 0) == (f & ~w == 0 and missing <= 1)
            if spend:
                assert spend >= den
            tests += 1
        # The nonattaining construction with one active block and
        # F=W, lambda=1, t=1/s. Every zero-cost edge grows with s.
        for s in (2 ** 7, 2 ** 12, 2 ** 20):
            t = F(1, s)
            assert s * t == 1
            q = price.bit_count() * t
            assert 0 < q < F(1, 4)
            assert big + s + t >= F(price.bit_count(), 16) / q
    print(f'K{n}: {len(prices)} binary costs, {len(terms)} partial matchings, '
          f'{tests} free-matching/vertex pairs, {3 * len(full)} block tests')


def min_price(n, paid):
    @cache
    def visit(vertices):
        if not vertices:
            return 0
        a, *rest = vertices
        return min(int((a, b) in paid) + visit(tuple(rest[:i] + rest[i+1:]))
                   for i, b in enumerate(rest))
    return visit(tuple(range(n)))


def odd_queries():
    # Include one padding pair. All edges across the two odd sides in
    # a copy, or between components, are charged. The lower bound t
    # is attained in these complete-graph examples.
    num = 0
    for m, t in ((2, 1), (2, 4), (4, 2), (4, 3), (6, 1), (6, 2)):
        n = m * t + 2
        for mask in range(1 << m):
            if mask.bit_count() % 2 == 0:
                continue
            paid = set(combinations(range(n), 2)) - {(n-2, n-1)}
            for i in range(t):
                for a, b in combinations(range(m), 2):
                    if (mask >> a ^ mask >> b) & 1 == 0:
                        paid.remove((m*i+a, m*i+b))
            assert min_price(n, paid) == t
            num += 1
    print(f'Binary cut prices: exact minimum t in {num} cases with 1 to 4 copies and padding.')


def residuals():
    # Unit-scale inputs. Signed z, both signs of fee, and two possible
    # exceptional sets on a perfect matching of K6.
    n = 6
    e = list(combinations(range(n), 2))
    ct = [0, 0]
    negative = 0
    for M in partial(tuple(range(n))):
        if len(M) != n // 2:
            continue
        for nh in (0, 1, 2, 3):
            H = set(M[:nh])
            for fee in (F(-1, 128), F(1, 128)):
                w = [int(f in M) for f in e]
                z = [F(9, 2) if f in H else F(7, 8) if f in M else
                     F((i % 3)-1, 128) for i, f in enumerate(e)]
                eta = sum(max(0, -v) for v in z)
                q = max(F(0), fee + sum(v for i, v in enumerate(z) if not w[i]))
                L = F(1, 2)
                alpha = L - q - eta
                assert 0 < alpha <= 1
                P = [max(z[i] - w[i], 0) if f not in H else 0 for i, f in enumerate(e)]
                Q = [max(w[i] - z[i], 0) for i in range(len(e))]
                spare = L - alpha - fee - sum(P)
                assert spare >= 0
                negative += int(eta > 0)
                for u in range(1, 1 << n, 2):
                    # Keep one of each pair of complementary odd sets.
                    if u.bit_count() % 2 == 0:
                        continue
                    D = {i for i, (a, b) in enumerate(e) if (u >> a ^ u >> b) & 1}
                    touches = len(H.intersection(e[i] for i in D))
                    price = sum(z[i] for i in D) + fee - L
                    assert price >= 0
                    if not touches:
                        result = (price + spare + sum(P[i] for i in range(len(e)) if i not in D)
                                  + sum(Q[i] for i in D))
                    else:
                        result = touches - alpha + sum(w[i] for i in D if e[i] not in H)
                    assert result == sum(w[i] for i in D) - alpha
                    ct[bool(touches)] += 1
    print(f'Signed residuals on K6: {negative} columns, {ct[0]} avoiding and {ct[1]} touching entries.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    binary_polytopes(4)
    binary_polytopes(6)
    odd_queries()
    residuals()
