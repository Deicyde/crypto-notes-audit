"""Small exact checks. No graph here is claimed to satisfy Setting."""
from collections import Counter
from itertools import combinations, product
from math import comb


def components(V, E):
    remaining = set(V)
    while remaining:
        seen = {remaining.pop()}
        old = set()
        while old != seen:
            old = seen.copy()
            for u, v in E:
                if u in seen and v in remaining:
                    seen.add(v)
                    remaining.remove(v)
                if v in seen and u in remaining:
                    seen.add(u)
                    remaining.remove(u)
        yield seen


def cut(C, E):
    return sum(1 << i for i, (u, v) in enumerate(E) if (u in C) != (v in C))


def parity(x):
    return x.bit_count() % 2


def core_test(k, E):
    V = set(range(k))
    if len(list(components(V, E))) != 1:
        return Counter()
    star = [cut({u}, E) for u in range(k)]
    bundles = [[(cut(C, E), sum(1 << v for v in C)) for C in components(V - {u}, E)]
               for u in range(k)]
    assignments = [(z, sum(parity(z & mask) << u for u, mask in enumerate(star)))
                   for z in range(1 << len(E))]
    checks = Counter(graphs=1)
    for q in filter(parity, range(1 << k)):
        required = set()
        for u, mask in enumerate(star):
            choices = {z & mask for z, _ in assignments}
            good = {x for x in choices if all(parity(x & b) == parity(q & c)
                                              for b, c in bundles[u])}
            assert len(good) == 2 ** (mask.bit_count() - len(bundles[u]))
            required.update((u, x) for x in good)
        singles = set()
        for z, a in assignments:
            violated = a ^ q
            if violated.bit_count() == 1:
                u = violated.bit_length() - 1
                singles.add((u, z & star[u]))
            assert any((u, z & star[u]) in required for u in range(k) if violated >> u & 1)
        assert required == singles
        checks.update(charges=1, assignments=len(assignments))
    return checks


def lifted_test(k, E, t, q):
    R = 2 ** t
    V = set(range(k))
    stars = [tuple(i for i, (v, w) in enumerate(E) if (u == v) != (u == w))
             for u in range(k)]
    nonloops = sorted(set().union(*stars))
    slots = {e: i for i, e in enumerate(nonloops)}
    total = sum((2 * R) ** len(s) * 2 ** (len(s) - len(list(components(V - {u}, E))))
                for u, s in enumerate(stars))
    # Enumerate complete pointer and table assignments, including every unused entry.
    views = [(a, b, table >> a & 1) for a, b, table in product(range(R), range(2), range(1 << R))]
    cells = Counter()
    singles = set()
    false = {}
    for all_views in product(views, repeat=len(E)):
        sig = tuple(all_views[e] for e in nonloops)
        cells[sig] += 1
        bad = set()
        for u, edges in enumerate(stars):
            local = tuple(all_views[e] for e in edges)
            if sum(b ^ y for _, b, y in local) % 2 != (q >> u & 1):
                bad.add((u, local))
        assert false.setdefault(sig, bad) == bad
        if len(bad) == 1:
            singles.update(bad)
    assert len(singles) == total
    assert len(cells) == (4 * R) ** len(nonloops)
    assert len(set(cells.values())) == 1
    assert (t + 2) * len(nonloops) >= 2
    # Build the indicator and clause from their signed bits on the complete
    # cube, independently of the view-based grouping above.
    width = t + 1 + R

    def fixed_bits(edges, local):
        mask = value = 0
        for e, (a, b, y) in zip(edges, local):
            mask |= ((1 << (t + 1)) - 1 | 1 << (t + 1 + a)) << (width * e)
            value |= (a | b << t | y << (t + 1 + a)) << (width * e)
        return mask, value

    products = []
    for sig, bad in false.items():
        u, local = min(bad & singles)
        assert all(sig[slots[e]] == v for e, v in zip(stars[u], local))
        mask, value = fixed_bits(nonloops, sig)
        cm, cv = fixed_bits(stars[u], local)
        assert mask.bit_count() == (t + 2) * len(nonloops)
        # A nonzero mixed difference on a two-coordinate face excludes affinity.
        first = mask & -mask
        second = (mask ^ first) & -(mask ^ first)

        def term(x):
            return int(x & mask == value) * (((x ^ cv) & cm).bit_count() - 1)

        assert term(value) - term(value ^ first) - term(value ^ second) + term(value ^ first ^ second) == -1
        products.append((mask, value, cm, cv))
    for point in range(1 << (width * len(E))):
        active = [((point ^ cv) & cm).bit_count() - 1
                  for mask, value, cm, cv in products if point & mask == value]
        assert active == [-1]
    print('lift', (k, E, t, q), 'points', sum(cells.values()), 'products', len(cells),
          'mandatory clauses', total, 'affine lines', total + 1)


cases = Counter()
for k in range(2, 6):
    possible = list(combinations(range(k), 2))
    for j in range(k - 1, len(possible) + 1):
        for E in combinations(possible, j):
            cases.update(core_test(k, E))
print('all connected labelled simple graphs on 2-5 vertices', dict(cases))
extras = [((0, 1), (0, 1), (1, 1)), ((0, 1), (1, 2), (1, 2), (1, 1))]
print('multigraphs', [dict(core_test(k, E)) for k, E in enumerate(extras, start=2)])
lifted_test(2, extras[0], 1, 1)
lifted_test(3, ((0, 1), (1, 2)), 2, 7)
lifted_test(3, ((0, 1), (1, 2), (2, 0)), 1, 1)
lifted_test(4, ((0, 1), (0, 2), (0, 3)), 1, 1)
pairs = 0
for t in range(1, 14):
    for n in range(1, 201):
        M, D = n * (t + 1 + 2 ** t), n // (2 * (t + 1))
        if n >= 128 and 2 * n > 3 * (t + 1):
            D = max(D, 2)
        assert sum(comb(M, i) for i in range(D + 1)) ** 2 < 8 ** n
        pairs += 1
print('exact integer dimension comparisons', pairs)

for n in range(128, 1001):
    # Extreme address length allowed by the small-axiom regime.
    t = (2 * n - 1) // 3 - 1
    M = n * (t + 1 + 2 ** t)
    assert (1 + M + comb(M, 2)) ** 2 < 8 ** n
print('quadratic dimension at maximal small-axiom address length', 1001 - 128)
