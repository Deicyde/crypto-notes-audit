"""Compare arbitrary split inputs with their port filters in Note 153."""
from itertools import permutations, product
from random import Random
from math import prod


def describe(n, edges):
    """Direct matching count and signed component sizes, independent of ports."""
    neighbors = [set() for _ in range(2*n)]
    for x,y in edges:
        neighbors[x].add(n+y)
        neighbors[n+y].add(x)
    remaining = set(range(2*n))
    imbalances = []
    while remaining:
        todo = [remaining.pop()]
        delta = 0
        while todo:
            v = todo.pop()
            delta += 1 if v >= n else -1
            nxt = remaining & neighbors[v]
            todo.extend(nxt)
            remaining.difference_update(nxt)
        imbalances.append(delta)
    sums = {0}
    for z in imbalances:
        sums |= {a+z for a in sums}
    rows = sorted(neighbors[:n], key=len)
    def count(i, used):
        if i == n:
            return 1
        return sum(count(i+1, used | {u}) for u in rows[i] - used)
    return count(0, set()), 1 in sums, sorted(imbalances)


def check_family(h, sigma, samples=0):
    # Each side has h old vertices, with d+1 ports and d links per old pair.
    d = len(sigma)-1
    n = h*(2*d+1)
    def port(u,c):
        return (2*d+1)*u+c
    def link(u,j):
        return (2*d+1)*u+d+1+j
    def internal(side,u,j,k):
        p, l = port(u,j+k), link(u,j)
        return (p,l) if side == 0 else (l,p)
    H = [internal(b,u,j,k) for b in range(2) for u in range(h)
         for j in range(d) for k in range(2)]
    ext = {(port(u,c),port(perm[u],c)):(u,perm[u],c)
           for c,perm in enumerate(sigma) for u in range(h)}
    H.extend(ext)
    assert len(H) == len(set(H)) == h*(5*d+1)
    for b in range(2):
        degrees = [sum(e[b] == i for e in H) for i in range(n)]
        assert max(degrees) == min(d+1,3)
        assert degrees.count(3) == h*max(0,d-1)
    def run(E):
        # Compute intervals directly from absent edges.
        def interval(b,u):
            lo, hi = 0, d
            for j in range(d):
                if internal(b,u,j,1) not in E:
                    lo = max(lo,j+1)
                if internal(b,u,j,0) not in E:
                    hi = min(hi,j)
            return set(range(lo,hi+1))
        good = [[interval(b,u) for u in range(h)] for b in range(2)]
        W = [[0]*h for _ in range(h)]
        for edge,(u,v,c) in ext.items():
            if edge in E and c in good[0][u] and c in good[1][v]:
                W[u][v] += 1
        O = {(u,v) for u in range(h) for v in range(h) if W[u][v]}
        weighted = sum(prod(W[u][p[u]] for u in range(h)) for p in permutations(range(h)))
        matching, surplus, delta = describe(n,E)
        compact, smaller, _ = describe(h,O)
        assert matching == weighted and bool(matching) == bool(compact)
        assert not surplus or smaller
        if matching and len(E) == n:
            assert compact == 1 and len(O) == h
        return smaller and not surplus, delta, O
    if samples:
        rnd = Random(153)
        masks = [rnd.getrandbits(len(H)) for _ in range(samples)]
    else:
        masks = range(1 << len(H))
    failures, connected, minimum = 0, 0, len(H)+1
    for mask in masks:
        E = {e for i,e in enumerate(H) if mask >> i & 1}
        false_conv, delta, _ = run(E)
        if false_conv:
            failures += 1
            connected += len(delta)==1
            minimum = min(minimum,len(E))
    if d >= 2:
        E = set(H) - {internal(0,u,0,0) for u in range(h)} - {internal(1,u,d-1,1) for u in range(h)}
        false_conv, delta, O = run(E)
        assert false_conv and not O and not any(delta)
        if h == 1:
            assert delta == [0] and len(E) == 9
    return len(masks),failures,connected,minimum if failures else None


if __name__ == '__main__':
    for h,d in [(1,1),(1,2),(2,1)]:
        for maps in product(permutations(range(h)),repeat=d+1):
            print('all inputs',h,maps,check_family(h,maps))
    for h,d in [(2,2),(3,2),(3,3)]:
        examples = list(permutations(range(h)))
        # Exhaust small permutation families at side two, otherwise try
        # repeated, cyclic and mixed permutations with the same path lengths.
        if h == 2:
            families = list(product(examples,repeat=d+1))
        else:
            families = [[examples[0]]*(d+1),
                        [tuple((u+c)%h for u in range(h)) for c in range(d+1)],
                        examples[:d+1]]
        stats = [check_family(h,maps,1000) for maps in families]
        print('sampled',h,d,len(families),'families',sum(t[0] for t in stats),'inputs')
