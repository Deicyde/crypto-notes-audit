"""Exact tests for the fixed-start distance obstruction. Run without -O."""
from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable assertions for the checks.")


def echelon(rows, d):
    a = [list(row) for row in rows]
    r = 0
    for j in range(d):
        k = next((i for i in range(r,len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        for i in range(r+1,len(a)):
            if a[i][j]:
                u, v = a[r][j], a[i][j]
                a[i][j:] = [u*x-v*y for x,y in zip(a[i][j:], a[r][j:])]
        r += 1
    return r,a


def intersection(rows, d):
    r,a = echelon(rows,d)
    if r < d:
        return
    x = [0]*d
    for j in reversed(range(d)):
        x[j] = (F(a[j][-1])-sum(a[j][i]*x[i] for i in range(j+1,d)))/a[j][j]
    return tuple(x)


def distances(adj, start, allowed):
    dist = {start:0}
    todo = deque([start])
    while todo:
        v = todo.popleft()
        for u in adj[v] & allowed:
            if u not in dist:
                dist[u] = dist[v]+1
                todo.append(u)
    return dist


def run(p):
    d = p+2
    signs = list(product((-1,1),repeat=p))
    O, R = (0,)*d, (0,)*p+(2,0)
    rows = [(0,)*p+(0,-1,0),(0,)*p+(-4,1,0)]
    for j,sgn in product(range(p),(-1,1)):
        e = tuple(sgn*int(j==i) for i in range(p))
        rows += [e+(-1,0,0), e+(1,-2,2)]
    for v in signs:
        rows += [tuple(2*i for i in v)+(0,1-2*p,2*p-1),
                 tuple(8*i for i in v)+(-8*(p+1),3,1)]
    def slack(r,x):
        return r[-1]-sum(i*j for i,j in zip(r,x))
    def rank(S):
        return echelon((rows[i] for i in S),d)[0]
    A = F(2*p-1,2*p)
    layer = {O:4,R:0}
    near,far = {},{}
    for v in signs:
        x = tuple(A*i for i in v)
        layer[x+(2-A,0)] = 1
        for j in range(p):
            layer[tuple(i if l!=j else F(i,2) for l,i in enumerate(v))+(1,0)] = 2
        near[v] = x+(A,0)
        far[v] = tuple(F(i,4) for i in v)+(F(1,4),1)
        layer[near[v]],layer[far[v]] = 3,5
    if p <= 3:
        points = {x for B in combinations(rows,d)
                  if (x:=intersection(B,d)) and all(slack(r,x)>=0 for r in rows)}
        assert points == set(layer)
    tight = {}
    for x in layer:
        sl = [slack(r,x) for r in rows]
        assert min(sl) == 0
        tight[x] = frozenset(i for i,t in enumerate(sl) if t==0)
        assert rank(tight[x]) == d
    adj = {x:set() for x in layer}
    for x,y in combinations(layer,2):
        common = tight[x] & tight[y]
        if len(common)>=d-1 and rank(common)==d-1:
            adj[x].add(y)
            adj[y].add(x)
    assert distances(adj,R,set(layer)) == layer
    assert all(set(move) == set(layer) and max(move.values()) <= 5
               for move in (distances(adj,x,set(layer)) for x in layer))
    assert set.union(*(set(t) for t in tight.values() if len(t)==d)) == set(range(len(rows)))
    assert len(tight[O]) == 2*p+2
    required = set()
    for v in signs:
        assert adj[far[v]] == {O}
        assert len(tight[near[v]]) == len(tight[far[v]]) == d
        T = tight[near[v]] & tight[far[v]]
        assert len(T)==p and rank(T)==p
        required.add(T)
    assert len(required) == 2**p
    labels = defaultdict(set)
    count = 0
    for x,t in tight.items():
        for B in combinations(sorted(t),d):
            if rank(B) < d:
                continue
            if x==O:
                count += 1
                assert sum(T.issubset(B) for T in required) <= 2
                # The two bottom facets for coordinate zero are rows 2 and 4.
                if not {1,2,4}.issubset(B):
                    continue
            for k in range(d+1):
                for T in combinations(B,k):
                    labels[T].add(x)
    assert count == (p+1)*2**p
    assert sum(len(T)==d and O in S for T,S in labels.items()) == 2**(p-1)
    assert all(O in labels[tuple(sorted(T))] for T in required)
    for T,S in labels.items():
        assert len(distances(adj,next(iter(S)),S))==len(S)
        assert len(T)<d or len(S)==1
    print(f"d={d} rows={len(rows)} vertices={len(layer)} edges={sum(map(len,adj.values()))//2}"
          f" all bases at O={count} minimum={2**(p-1)} connected labels={len(labels)}"
          f" {'all intersections' if p<=3 else 'predicted points'}")


for p in (2,3,4,5,6):
    run(p)
