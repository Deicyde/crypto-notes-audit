"""Independent rational checks of the linear-size facet construction."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def eliminate(rows, d):
    # Integer row operations on an augmented matrix, leaving pivots
    # in separate columns. The final column is never used as a pivot.
    pivots = {}
    for vector in rows:
        for j in range(d):
            if vector[j] == 0:
                continue
            if j not in pivots:
                pivots[j] = vector
                break
            u = pivots[j]
            vector = tuple(u[j]*b-vector[j]*a for a, b in zip(u, vector))
    return pivots


def vertex(rows, d):
    pv = eliminate(rows, d)
    if len(pv) < d:
        return None
    z = [0]*d
    for j in reversed(range(d)):
        a = pv[j]
        z[j] = (F(a[d]) - sum(a[i]*z[i] for i in range(j+1,d))) / a[j]
    return tuple(z)


def walk(graph, allowed, start):
    layer, todo = {start: 0}, [start]
    for u in todo:
        for v in graph[u] & allowed:
            if v not in layer:
                layer[v] = layer[u]+1
                todo.append(v)
    return layer


def verify(p):
    d = p+2
    B, T, G = 'B', 'T', 'G'
    rows = {B:(0,)*p+(0,-1,0), T:(0,)*p+(-4,1,0), G:(0,)*p+(-8,3,1)}
    for i in range(1,p+1):
        a, b = p+i, 3*p+2-i
        for s in (-1,1):
            e = tuple(s*int(i == j) for j in range(1,p+1))
            rows['L',i,s] = e+(-1,0,0)
            rows['U',i,s] = tuple(b*y for y in e)+(a,-2*a,2*a)

    def slack(row, z):
        return row[d] - sum(c*x for c,x in zip(row,z))

    def rank(labels):
        return len(eliminate((rows[label] for label in labels), d))

    assert len(rows) == 4*d-5
    assert all(slack(r,(0,)*p+(1,1))>0 for r in rows.values())
    assert all(sum(x*y for x,y in zip(r,(0,)*p+(1,2)))<=0 for r in rows.values())

    # Actual vertices are indexed by predicted distance from R and sign.
    O, R = (p+1,()), (0,())
    signs = list(product((-1,1), repeat=p))
    points = {O:(0,)*d, R:(0,)*p+(2,0)}
    for v in signs:
        for i in range(1,p+1):
            t = F(p+i,2*p+1)
            x = tuple(s*min(t, (2-t)*F(p+j,3*p+2-j)) for j,s in enumerate(v,1))
            points[p+1-i,v] = x+(t,0)
        points[p+2,v] = tuple(F(s,4) for s in v)+(F(1,4),1)
    assert len(set(points.values())) == (p+1)*2**p + 2
    if p <= 4:
        got = set()
        for subset in combinations(rows.values(), d):
            z = vertex(subset, d)
            if z is not None and all(slack(r,z)>=0 for r in rows.values()):
                got.add(z)
        assert got == set(points.values())
    tight = {}
    for u,z in points.items():
        gap = {k:slack(r,z) for k,r in rows.items()}
        assert min(gap.values()) == 0
        tight[u] = frozenset(k for k,a in gap.items() if a == 0)
        assert rank(tight[u]) == d
        if u not in (O,R):
            assert len(tight[u]) == d
    assert set.union(*(set(t) for t in tight.values() if len(t)==d)) == set(rows)

    # Use all rows common to the endpoints, independently of the proposed levels.
    graph = {u:set() for u in points}
    for u,v in combinations(points, 2):
        common = tight[u] & tight[v]
        if len(common) >= d-1 and rank(common) == d-1:
            graph[u].add(v)
            graph[v].add(u)
            assert abs(u[0]-v[0]) <= 1
    for v in signs:
        line = [R]+[(i,v) for i in range(1,p+1)]+[O,(p+2,v)]
        assert all(y in graph[x] for x,y in zip(line,line[1:]))
    assert walk(graph,points.keys(),R) == {v:v[0] for v in points}
    assert max(max(walk(graph,points.keys(),u).values()) for u in points) == d

    required = [tight[p,v] & tight[p+2,v] for v in signs]
    assert all(len(a)==p for a in required) and len(set(required)) == 2**p
    labels = defaultdict(set)
    choices = total = 0
    pair = {T, ('L',1,1), ('L',1,-1)}
    for u,t in tight.items():
        for b in combinations(t,d):
            if rank(b) != d:
                continue
            if u == O:
                total += 1
                assert sum(A.issubset(b) for A in required)<=2
                if not pair.issubset(b):
                    continue
                choices += 1
            for size in range(d+1):
                for label in combinations(b,size):
                    labels[frozenset(label)].add(u)
    assert choices == 2**(p-1) and total == (p+1)*2**p
    assert all(O in labels[a] for a in required)
    for label, vertices in labels.items():
        assert len(walk(graph,vertices,next(iter(vertices)))) == len(vertices)
        assert len(label)<d or len(vertices)==1
    print(f'd={d} facets={len(rows)} vertices={len(points)} diameter={d} '
          f'minimum={choices} total_at_O={total} connected_labels={len(labels)} '
          f'checked={"intersections" if p<=4 else "listed"}')


for p in range(2,7):
    verify(p)
