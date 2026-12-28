"""Exact three-dimensional checks. Rows mean ax+by+cz <= d."""
from collections import deque
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm


def cross(a, b):
    a, b = a[:3], b[:3]
    return tuple(a[i-2]*b[i-1] - a[i-1]*b[i-2] for i in range(3))


def dot(a, b):
    return sum(x*y for x, y in zip(a[:3], b))


def enumerate_graph(rows, bounded, simple):
    vertices = {}
    for a, b, c in combinations(rows, 3):
        u, v, w = cross(b, c), cross(c, a), cross(a, b)
        det = dot(a, u)
        if not det:
            continue
        num = tuple(a[3]*x + b[3]*y + c[3]*z for x, y, z in zip(u, v, w))
        if any((dot(r, num)-r[3]*det)*det > 0 for r in rows):
            continue
        p = tuple(F(x, det) for x in num)
        vertices[p] = {i for i, r in enumerate(rows) if dot(r, num) == r[3]*det}
    if simple:
        assert all(len(s) == 3 for s in vertices.values())
    # Each row exposes a two-dimensional region. In the unbounded
    # examples the vertical ray can also certify dimension.
    for i, r in enumerate(rows):
        points = [p for p, s in vertices.items() if i in s]
        a = points[0]
        directions = [tuple(x-y for x, y in zip(p, a)) for p in points[1:]]
        if not bounded:
            assert r[2] <= 0
            if r[2] == 0:
                directions.append((0, 0, 1))
        assert any(any(cross(u, v)) for u, v in combinations(directions, 2))
    graph = {p: set() for p in vertices}
    for a, b in combinations(vertices, 2):
        both = vertices[a] & vertices[b]
        if any(any(cross(rows[i], rows[j])) for i, j in combinations(both, 2)):
            graph[a].add(b)
            graph[b].add(a)
    return graph, vertices


def distances(graph, start, allowed):
    d = {start: 0}
    todo = deque([start])
    while todo:
        p = todo.popleft()
        for q in graph[p] & allowed:
            if q not in d:
                d[q] = d[p]+1
                todo.append(q)
    assert set(d) == allowed
    return d


def check(rows, face, a, b, bounded, simple):
    graph, tight = enumerate_graph(rows, bounded, simple)
    allv = set(graph)
    fv = {v for v in tight if face in tight[v]}
    ds = {v: distances(graph, v, allv) for v in allv}
    n = len(rows)
    expected = (n-1)//2 if bounded else n-3
    intrinsic = distances(graph, a, fv)[b]
    ambient = ds[a][b]
    assert intrinsic == expected
    assert ambient == min(intrinsic, 2+int(simple))
    if not simple:
        assert ambient == max(max(d.values()) for d in ds.values())
    # Verify the layer condition from every possible graph root.
    for dist in ds.values():
        levels = {dist[p] for p in fv}
        assert len(levels) == max(levels)-min(levels)+1
    return intrinsic, ambient


def pyramid(n, bounded):
    m = n-2 if bounded else n-3
    rows = [(0, 1, 0, 1)]
    rows += [(2*i+1, -i*(i+1), -1, 0) for i in range(m)]
    rows += [(-m, 0, 1, 0)] if bounded else [(-1, 0, 0, 0), (1, -m, 0, 0)]
    j = (n-1)//2 if bounded else m
    return check(rows, 0, (0, 1, 0), (j, 1, j*j), bounded, False)


def cut(rows, vertex, a, bounded):
    graph, tight = enumerate_graph(rows, bounded, True)
    assert vertex in graph[a]
    row = tuple(sum(rows[i][j] for i in tight[vertex]) for j in range(4))
    eps = min(row[3]-dot(row, p) for p in graph if p != vertex)/2
    assert eps > 0
    raw = (*row[:3], row[3]-eps)
    vals = [int(v*eps.denominator) for v in raw]
    scale = gcd(*vals)
    rows.append(tuple(v//scale for v in vals))
    alpha = eps/(row[3]-dot(row, a))
    return tuple(x+alpha*(y-x) for x, y in zip(vertex, a))


def simple_family(bounded, last):
    a, b = (0, 0, 0), (1, 0, 1)
    rows = [(0, -1, 0, 0), (-1, 0, 0, 0), (1, 1, 0, 1), (0, 0, -1, 0)]
    rows.append((0, 0, 1, 1) if bounded else (2, 2, -1, 1))
    next_cut = [(1, 0, 0), (0, 0, 1)] if bounded else [(F(1, 2), 0, 0)]
    out = {}
    for n in range(5, last+1):
        out[n] = check(rows, 0, a, b, bounded, True)
        if n < last:
            j = (n-5) % len(next_cut)
            next_cut[j] = cut(rows, next_cut[j], a, bounded)
    return out


last = 20
unbounded, bounded = simple_family(False, last), simple_family(True, last)
print('n  unbounded  unbounded-simple  bounded  bounded-simple  (face, graph)')
for n in range(5, last+1):
    print(n, pyramid(n, False), unbounded[n], pyramid(n, True), bounded[n])
print('Facet dimensions, ambient distances, face distances and all root intervals verified.')
