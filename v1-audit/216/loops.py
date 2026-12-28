"""Exact checks for the finite-ball argument. Use Python 3 with assertions on."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("run without -O")


def graphs(n):
    # Work down the upper triangle of the edge-multiplicity matrix, by rows.
    def row(v, degrees, edges):
        if v == n:
            yield edges
            return
        for loops in range(degrees[v] // 2 + 1):
            for ends in combinations_with_replacement(range(v + 1, n), degrees[v] - 2 * loops):
                left = degrees[:]
                for z in ends:
                    left[z] -= 1
                if min(left) >= 0:
                    yield from row(v + 1, left, edges + ((v, v),) * loops + tuple((v, z) for z in ends))
    return row(0, [3] * n, ())


def geometry(n, R):
    checked = looped = parallel = disconnected = darts = 0
    for edges in graphs(n):
        checked += 1
        assert 2 * len(edges) == 3 * n
        looped += any(x == y for x, y in edges)
        parallel += len(set(edges)) < len(edges)
        endpoint = [x for e in edges for x in e]
        ports = [[h for h, u in enumerate(endpoint) if u == x] for x in range(n)]
        assert all(len(p) == 3 for p in ports)
        # Lean's rotated port states, with each half-edge h reversed by h xor 1.
        step = {}
        for u, p in enumerate(ports):
            for offset, i in product(range(3), repeat=2):
                h = p[(offset + i) % 3]
                v = endpoint[h ^ 1]
                step[u, offset, i] = (v, (ports[v].index(h ^ 1) - i) % 3, h)
        for (u, r, i), (v, s, h) in step.items():
            assert step[v, s, i] == (u, r, h ^ 1)

        # Compare reduced letter words mapped by these ports against the direct
        # paths of half-edges. Check every layer against simple-graph distances.
        balls = []
        separate = False
        for u in range(n):
            seen, layer = {u: 0}, {u}
            while layer:
                layer = {endpoint[h ^ 1] for v in layer for h in ports[v]} - seen.keys()
                if layer:
                    depth = 1 + max(seen.values())
                    seen.update((v, depth) for v in layer)
            separate |= len(seen) < n
            paths = {(): u}
            frontier = [((), u, 0, None)]
            for d in range(1, R + 1):
                new = []
                for path, v, offset, last in frontier:
                    available = set(ports[v])
                    if path:
                        available.remove(path[-1] ^ 1)
                    for i in range(3):
                        if i != last:
                            z, s, h = step[v, offset, i]
                            available.remove(h)
                            new.append((path + (h,), z, s, i))
                    assert not available
                frontier = new
                paths.update((p, v) for p, v, _, _ in new)
                assert len(paths) == 3 * 2**d - 2
                assert set(paths.values()) == {v for v in seen if seen[v] <= d}
            balls.append(paths)
        disconnected += separate
        # Make the two distinct half-trees of the edge even for a loop.
        # Check both ordered views against the opposite incidence.
        for h, u in enumerate(endpoint):
            v = endpoint[h ^ 1]
            darts += 1
            shared = 0
            for p, z in balls[u].items():
                q = p[1:] if p and p[0] == h else (h ^ 1,) + p
                if len(q) <= R:
                    assert balls[v][q] == z
                    assert (q[1:] if q and q[0] == (h ^ 1) else (h,) + q) == p
                    shared += 1
                else:
                    assert q not in balls[v]
            assert shared == 2 * (2**R - 1)
    print('vertices', n, 'graphs', checked, 'looped', looped, 'parallel', parallel,
          'disconnected', disconnected, 'ordered edge views', darts)


def near_monochrome(p, q):
    # q[i] applies to the whole (i,i+1) bundle. Color 1 means red.
    n, Q = len(q) + 1, max(q)
    yield (1,) * n, p - Q / 2
    yield (0,) * n, 1 - p - Q / 2
    a = F(0)
    for b in sorted(set(q) - {0}):
        x = [0]
        for v in q:
            x.append(x[-1] ^ int(v >= b))
        yield tuple(x), (b - a) / 2
        yield tuple(1 - z for z in x), (b - a) / 2
        a = b


def check_laws():
    limit, eps = F('0.08012'), F('0.00001')
    laws = pairs = 0
    for n in [2, 4, 6]:
        edges = [(0, 0), (n - 1, n - 1)]
        for i in range(n - 1):
            edges.extend([(i, i + 1)] * (1 + i % 2))
        assert all(sum((i == v) + (j == v) for i, j in edges) == 3 for v in range(n))
        for p in (F(1, 2) - eps, F(1, 2), F(1, 2) + eps):
            for q in product((F(0), limit / 2, limit), repeat=n - 1):
                law = list(near_monochrome(p, q))
                assert sum(t for x, t in law) == 1 and min(t for x, t in law) >= 0
                assert sum(t for x, t in law if len(set(x)) == 1) == 1 - max(q)
                assert sum(t * abs(sum(x) - n//2) for x, t in law) >= F('0.45994') * n
                laws += 1
                for i, j in edges:
                    d = F(0) if i == j else q[i] / 2
                    table = [F(0)] * 4
                    for x, t in law:
                        table[2 * x[i] + x[j]] += t
                    assert table == [1 - p - d, d, d, p - d]
                    pairs += 1
    N, R = 2**525000, 2**18 + 241
    spacing = 2 * R + 1
    M = (N + spacing - 1) // spacing
    assert (M - 1) * spacing < N <= M * spacing
    assert M > 2**524980 and (F(1, 2) + eps)**2 < F(1, 2)
    assert F(2**R, 2**(525000//2)) == F(1, 2**115)
    assert eps + F(1, 2**115) < F('0.45994') == (1 - limit) / 2
    print('test laws', laws, 'full edge tables', pairs)
    print('independent spacing', spacing, 'sample count > 2^524980')
    print('monochromatic mass possible >=', 1 - limit, 'mean imbalance per vertex >=', (1 - limit) / 2)


if __name__ == '__main__':
    for order in (2, 4, 6):
        geometry(order, 4)
    check_laws()
