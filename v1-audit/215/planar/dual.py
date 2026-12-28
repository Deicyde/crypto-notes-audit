"""Real duality, dual cuts and exact orientation counts. Python 3.10+."""
from collections import Counter, deque
from itertools import product
from math import prod


def make_pair(k, parallel, joined):
    # Primal: three internally disjoint paths, a leaf, a separate cycle, an isolate.
    # Dual: a triangle of bundles, a loop, and a bundle joined at zero or separate.
    g = 4*k+3
    lens = [1,1,g-1] if parallel else [2*k+1,2*k+2,2*k+2]
    G,D = [],[]
    n = 2
    for i,l in enumerate(lens):
        p = [0]+list(range(n,n+l-1))+[1]
        n += l-1
        G.extend(zip(p,p[1:]))
        D.extend([(i,(i+1)%3)]*l)
    G.append((1,n))
    D.append((0,0))
    n += 1
    G.extend((n+i,n+(i+1)%g) for i in range(g))
    D.extend([(0,3) if joined else (3,4)]*g)
    # Change reference directions on both sides of the same edge.
    for j in range(1,len(G),3):
        G[j],D[j] = G[j][::-1],D[j][::-1]
    return G,n+g+1,D,6,lens


def neighbors(n,G):
    adj = [set() for _ in range(n)]
    for a,b in G:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def components(adj):
    used = set()
    roots = []
    for i in range(len(adj)):
        if i in used:
            continue
        roots.append(i)
        queue = [i]
        used.add(i)
        for x in queue:
            for y in adj[x]-used:
                used.add(y)
                queue.append(y)
    return roots


def girth(adj):
    # Shortest closed odd walk, hence shortest odd cycle.
    answer = len(adj)+1
    for start in range(len(adj)):
        queue = deque([(start,0)])
        seen = {(start,0)}
        while queue:
            x,l = queue.popleft()
            if x==start and l%2:
                answer = min(answer,l)
                break
            for y in adj[x]:
                key = (y,(l+1)%2)
                if key not in seen:
                    seen.add(key)
                    queue.append((y,l+1))
    return answer


def boundary(edges,n,weights):
    ans = [0]*n
    for (a,b),w in zip(edges,weights,strict=True):
        ans[a] += w
        ans[b] -= w
    return tuple(ans)


def verify_polarity(G,n,D,d,g):
    c = len(components(neighbors(n,G)))
    b = len(components(neighbors(d,D)))
    # Rank and inclusion prove equality of the actual real spaces.
    assert len(G)==len(D)==n-c+d-b
    for u in range(n):
        assert not any(boundary(D,d,[(u==x)-(u==y) for x,y in G]))
    cuts = Counter(tuple(int(x in S)^int(y in S) for x,y in D)
                   for mask in range(1<<d)
                   for S in [{v for v in range(d) if (mask>>v)&1}])
    assert set(cuts.values())=={2**b} and len(cuts)==2**(len(G)-n+c)
    assert all(all(z%2==0 for z in boundary(G,n,f)) for f in cuts)
    assert min(sum(f) for f in cuts if sum(f)%2)==girth(neighbors(n,G))==g
    return sorted(sum(f) for f in cuts)


def orientation_count(D,d,m):
    # One branch per actual choice of endpoints. Distinguish parallel edge names.
    counts = {(0,)*d:1}
    for a,b in D:
        out = Counter()
        for row,num in counts.items():
            for i,j in {(a,b),(b,a)}:
                y = list(row)
                y[i] = (y[i]+1)%m
                y[j] = (y[j]-1)%m
                out[tuple(y)] += num
        counts = out
    return counts.get((0,)*d,0)


def maps_on_paths(lens,g,m):
    # Walks in the target cycle with prescribed first and last vertex.
    p = [1]+[0]*(m-1)
    paths = [p]
    for _ in range(g):
        p = [p[i-1]+p[(i+1)%m] for i in range(m)]
        paths.append(p)
    theta = m*sum(prod(paths[l][i] for l in lens) for i in range(m))
    return theta * 2 * (m*paths[g][0]) * m  # leaf, cycle, isolated vertex


def floor_test(G,n,D,d,k):
    m = 2*k+1
    adj = neighbors(n,G)
    roots = components(adj)
    colors = {v:0 for v in roots}
    order = [v for v in range(n) if v not in colors]
    # Visit a connected frontier to avoid guessing unrelated colors.
    fixed = set(roots)
    for j in range(len(order)):
        v = max(order[j:],key=lambda t:len(adj[t]&fixed))
        h = order.index(v,j)
        order[j],order[h] = v,order[j]
        fixed.add(v)
    signed = set()

    def visit(j):
        if j<len(order):
            v = order[j]
            for a in range(m):
                if all((a-colors[w])%m in (1,m-1) for w in adj[v] if w in colors):
                    colors[v] = a
                    visit(j+1)
                    del colors[v]
            return
        # Integer potential t divided by k, shifted globally by -1/(2k).
        t = [(-k*colors[v])%m for v in range(n)]
        f = tuple(t[a]-t[b] for a,b in G)
        assert all(abs(z) in (k,k+1) for z in f)
        assert not any(boundary(D,d,f))
        assert all((2*((2*t[v]-1)//2)-colors[v])%m==(-2)%m for v in range(n))
        signs = tuple((colors[a]-colors[b])%m for a,b in G)
        assert all(z%m==0 for z in boundary(D,d,signs))
        assert signs not in signed
        signed.add(signs)

    visit(0)
    return len(signed)


for k,parallel in [(1,False),(1,True),(2,False),(4,False),(7,False)]:
    m,g = 2*k+1,4*k+3
    for joined in (True,False):
        G,n,D,d,lens = make_pair(k,parallel,joined)
        sizes = verify_polarity(G,n,D,d,g)
        count = orientation_count(D,d,m)
        c = len(components(neighbors(n,G)))
        loops = sum(x==y for x,y in D)
        maps = maps_on_paths(lens,g,m)
        assert c==3 and loops==1 and maps==m**c*2**loops*count>0
        if k==1:
            assert floor_test(G,n,D,d,k)==2*count
        if joined:
            print('m',m,'paths',lens,'cut sizes',sizes)
            print('endpoint orientations',count,'signed assignments',2*count,'maps',maps)
print('Both dual layouts passed. All normalized maps tested at m=3.')

# Exercise nontrivial scaling and negative floors on two more full inputs.
for k in (2,4):
    m,g = 2*k+1,4*k+3
    G = [(j,(j+1)%g) for j in range(g)]+[(0,g)]
    D = [(0,1)]*g+[(1,1)]
    for j in range(0,g,2):
        G[j],D[j] = G[j][::-1],D[j][::-1]
    assert verify_polarity(G,g+2,D,2,g)==[0,g]
    z = floor_test(G,g+2,D,2,k)
    assert z==2*orientation_count(D,2,m)
    print('Cycle, leaf and isolate: m',m,'normalized floor tests',z)
