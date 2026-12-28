"""Exact facet tests for the two simple polygon families, using only Python 3."""
from collections import deque
from fractions import Fraction
from itertools import combinations


def constraints(n, bounded):
    # Each row is a*x + b*y <= c.
    if bounded:
        return [(2*i+1, -1, i*(i+1)) for i in range(n-1)] + [(1-n, 1, 0)]
    return [(2*i, -1, i*i) for i in range(n)]


def incidence(n, bounded):
    rows = constraints(n, bounded)
    points = {}
    for (a,b,c), (d,e,f) in combinations(rows, 2):
        det = a*e - b*d
        if not det:
            continue
        x = Fraction(c*e-b*f, det)
        y = Fraction(a*f-c*d, det)
        slacks = [r-p*x-q*y for p,q,r in rows]
        if min(slacks) < 0:
            continue
        assert slacks.count(0) == 2
        points[x,y] = sum(1 << j for j,s in enumerate(slacks) if s == 0)
    expected = ([(i,i*i) for i in range(n)] if bounded else
                [(Fraction(2*i+1, 2), i*(i+1)) for i in range(n-1)])
    assert sorted(points) == expected
    labels = [points[v] for v in expected]
    assert all(any(s & (1 << i) for s in labels) for i in range(n))
    return labels


def distances(graph, v, allowed):
    dist = {v: 0}
    todo = deque([v])
    while todo:
        u = todo.popleft()
        for w in graph[u] & allowed:
            if w not in dist:
                dist[w] = dist[u]+1
                todo.append(w)
    return dist


def check(n, bounded):
    labels = incidence(n, bounded)
    vertices = set(range(len(labels)))
    graph = [{v for v in vertices if v != u and (s & labels[v])}
             for u, s in enumerate(labels)]
    dist = [distances(graph, u, vertices) for u in range(len(labels))]
    D = max(max(d.values()) for d in dist)
    assert D == (n//2 if bounded else n-2)
    bad = []
    for t in range(1 << n):
        active = {v for v,s in enumerate(labels) if s & t == t}
        if active:
            assert set(distances(graph, min(active), active)) == active
        absent = {v for v,s in enumerate(labels) if not (s & t)}
        if absent and set(distances(graph, min(absent), absent)) != absent:
            bad.append(t)
    threshold = 6 if bounded else 5
    assert bool(bad) == (n >= threshold)
    if bad:
        assert min(t.bit_count() for t in bad) == (2 if bounded else 1)
        assert dist[0][D] == D
        avoid = ((1 << n)-1) ^ (labels[0] | labels[D])
        assert avoid in bad
        assert [i for i,s in enumerate(labels) if not (s & avoid)] == [0,D]
        assert avoid.bit_count() == n-4
        if n == threshold:
            print(f'n={n}, tight sets =',
                  [tuple(i for i in range(n) if s >> i & 1) for s in labels])
            print('  avoid', [i for i in range(n) if avoid >> i & 1],
                  'layers', [0,D], 'diameter', D)
    return len(bad)


for bounded in (False, True):
    print('bounded polygon' if bounded else 'unbounded epigraph')
    print('disconnected avoidance sets by n =',
          {n:check(n,bounded) for n in range(3 if bounded else 2, 15)})


def sliced_box(d):
    # x1,x2,x3 in [0,2], the other coordinates >= 0, total 3.
    # Solve for each possible single coordinate not at a bound.
    points = {}
    for free in range(d+1):
        for upper in range(8):
            if upper >> free & 1:
                continue
            p = [2 * (upper >> i & 1) for i in range(d+1)]
            p[free] = 3-sum(p)
            if p[free] < 0 or (free < 3 and p[free] > 2):
                continue
            tight = {i for i,x in enumerate(p) if x == 0}
            tight |= {d+1+i for i,x in enumerate(p[:3]) if x == 2}
            assert len(tight) == d and tuple(p) not in points
            points[tuple(p)] = tight
    assert len(points) == 6 + 4*(d-2)
    assert set.union(*points.values()) == set(range(d+4))
    graph = {p:{q for q,u in points.items() if len(u & t) == d-1}
             for p,t in points.items()}
    assert all(len(adj) == d for adj in graph.values())
    D = 0
    for p in points:
        dist = distances(graph,p,points.keys())
        assert len(dist) == len(points)
        D = max(D, max(dist.values()))
    u,v = sorted(p for p,t in points.items() if t.isdisjoint({0,d+1}))
    assert u[:3] == (1,0,2) and v[:3] == (1,2,0)
    assert distances(graph,u,points.keys())[v] == D == 3
    return len(points)


print('bounded slices, diameter pair alone survives in every dimension tested')
print('vertices by d =', {d:sliced_box(d) for d in range(2, 25)})
