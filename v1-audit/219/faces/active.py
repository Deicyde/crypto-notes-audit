"""Check the affine-hull example by integer arithmetic. Python 3.10+."""
from collections import deque
from itertools import combinations, product
from math import gcd


def rank(rows):
    basis = {}
    for v in rows:
        while any(v):
            j = next(i for i, x in enumerate(v) if x)
            if j not in basis:
                basis[j] = v
                break
            w = basis[j]
            v = tuple(w[j] * x - v[j] * y for x, y in zip(v, w, strict=True))
            g = gcd(*v)
            if g > 1:
                v = tuple(x // g for x in v)
    return len(basis)


def example(d, c, n, graph=False):
    h = min(d - 3, (n - c) // 2)
    q = d - h - 3
    a = c - q
    r = q + 3
    m = c + h
    assert d >= 4 and c >= d and h > 0 and a >= 4

    def unit(i, scale=1):
        return tuple(scale * (j == i) for j in range(m))

    # Coordinates (x,y,t), orthant, cube and auxiliary zeros.
    rows = []
    witnesses = []
    for i in range(a):
        v = [2 * i, -1, -i * i] + [0] * (m - 3)
        if i >= 3:
            v[d + i - 3] = 1
        rows.append((tuple(v), 0))
        witnesses.append((i, i*i, 1) + (1,)*q + (0,)*(m-r))
    for i in range(3, r):
        rows.append((unit(i, -1), 0))
        witnesses.append((0, 1, 0) + tuple(int(j != i) for j in range(3, r)) + (0,)*(m-r))
    for i in range(r, d):
        for sign in (-1, 1):
            rows.append((unit(i, sign), 1))
            witnesses.append((0, 1, 0) + (1,)*q + unit(i, sign)[r:])
    facets = len(rows)
    assert facets == c + 2*h <= n
    for i in range(d, m):
        rows.extend([(unit(i, s), 0) for s in (-1, 1)])
    eq = set(range(facets, len(rows)))

    def active(x):
        slack = [b - sum(z * y for z, y in zip(v, x, strict=True)) for v, b in rows]
        assert min(slack) >= 0
        return {j for j, s in enumerate(slack) if s == 0}

    def dim(indices, width=m):
        return rank(rows[i][0][:width] for i in indices)

    assert active((0, 1, 0) + (1,)*q + (0,)*(m-r)) == eq
    for j, x in enumerate(witnesses):
        assert active(x) == eq | {j}
    u = active((0,)*r + (-1,)*h + (0,)*(m-d))
    v = active((0,)*r + (1,)*h + (0,)*(m-d))
    common = (u & v) - eq
    assert common == set(range(c))
    assert dim(common) == c and dim(common, d) == r
    assert dim(u & v) == m-h
    for t in (u, v):
        assert dim(t) == m and dim(t - eq, d) == d
    if graph:
        tight = [active((0,)*r + x + (0,)*(m-d)) for x in product((-1, 1), repeat=h)]
        neighbors = [set() for _ in tight]
        for i, j in combinations(range(len(tight)), 2):
            diff = (i ^ j).bit_count()
            assert m - dim(tight[i] & tight[j]) == diff
            if diff == 1:
                neighbors[i].add(j)
                neighbors[j].add(i)
        distance = {0: 0}
        queue = deque([0])
        while queue:
            i = queue.popleft()
            for j in neighbors[i]:
                if j not in distance:
                    distance[j] = distance[i] + 1
                    queue.append(j)
        assert distance == {i: i.bit_count() for i in range(1 << h)}
        print(f'd={d} c={c} facets={facets} rows={len(rows)} ambient={m} '
              f'common ranks={c}/{r} vertices={len(tight)} distance={distance[len(tight)-1]}')


if __name__ == '__main__':
    count = 0
    for d in range(4, 15):
        for c in (d, d+1, d+3):
            for n in range(c+2, c+2*(d-3)+3):
                example(d, c, n)
                count += 1
    print('Facet, rank and dimension checks:', count)
    for h in range(1, 8):
        d = 2*h+3
        example(d, d, d+2*h, graph=True)
