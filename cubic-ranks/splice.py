"""Connectivity, local isomorphisms and splicing tests for AllPrimes.md."""
from collections import Counter, deque
from cubic import check_structure, cubic, rank, ternary


def block(step):
    rows,_ = ternary(4,[1,step],1,[[(0,0),(0,step)]])
    return cubic(rows)


def splice(X, Y):
    G, colors = {}, {}
    # Delete opposite colors. The arbitrary port matching is transported by
    # each template's local neighbor order, independently of the sheet.
    exposed = []
    for i,(g,c) in enumerate((X,Y)):
        root = (0,"row",0,0) if i==0 else (0,"a","z",0)
        assert c[root] == i
        for x, ns in g.items():
            if x != root:
                G[i,x] = {(i,y) for y in ns if y != root}
                colors[i,x] = c[x]
        exposed.append([(i,y) for y in sorted(g[root],key=lambda u:u[1:])])
    for x,y in zip(*exposed):
        G[x].add(y)
        G[y].add(x)
    check_structure(G,colors)
    return G,colors


def vertex_test(pair):
    # For each omitted vertex test connectivity and absence of articulation
    # points in the remaining graph by depth-first search and low links.
    g,_ = pair
    index = dict(zip(g,range(len(g))))
    ns = [[index[w] for w in adj] for adj in g.values()]
    n = len(ns)
    for omit in range(n):
        root = int(omit==0)
        d = [-1]*n
        low = [-1]*n
        d[root] = low[root] = 0
        stack = [(root,-1,iter(ns[root]))]
        next_id = 1
        children = 0
        while stack:
            v,parent,edges = stack[-1]
            u = next(edges,None)
            if u is None:
                stack.pop()
                if parent!=-1:
                    if parent!=root:
                        assert low[v]<d[parent]
                    if low[v]<low[parent]:
                        low[parent] = low[v]
                continue
            if u==parent or u==omit:
                continue
            if d[u]!=-1:
                if low[v]>d[u]:
                    low[v] = d[u]
            else:
                if v==root:
                    children += 1
                d[u] = low[u] = next_id
                next_id += 1
                stack.append((u,v,iter(ns[u])))
        assert children == 1 and next_id == n-1
    print(f"order={n}, all {n} vertex deletions leave connected graphs without articulations")


def signatures(pair,r,joined):
    # These are explicit encodings of full rooted induced balls. We do
    # not require a canonical graph labeling. Equal encodings are enough.
    g,colors = pair
    key = (lambda u:(u[0],u[1][1:])) if joined else (lambda u:u[1:])
    indexed = {v:sorted(ns,key=key) for v,ns in g.items()}
    def encode(v):
        ids = {v:0}
        queue = deque([(v,0)])
        while queue:
            x,d = queue.popleft()
            if d == r:
                continue
            for y in indexed[x]:
                if y not in ids:
                    ids[y]=len(ids)
                    queue.append((y,d+1))
        return tuple((colors[x],tuple(sorted(ids[y] for y in indexed[x] if y in ids))) for x in ids)
    return Counter(encode(v) for v in g)


if __name__ == "__main__":
    A,B = block(1),block(2)
    C,D = splice(A,A),splice(B,A)
    for pair in [A,B,C,D]:
        vertex_test(pair)
    for joined, X,Y in [(False,A,B),(True,C,D)]:
        for r in range(6):
            assert signatures(X,r,joined)==signatures(Y,r,joined)
            print(f"joined={joined}, all {len(X[0])} rooted colored {r}-balls matched with multiplicities")
    for p in (2,3,5,7,11):
        ra,rb,rc,rd = [rank(pair[0].values(),p) for pair in (A,B,C,D)]
        assert ra-rb == rc-rd == 2
        assert abs(rc-2*ra)<=10 and abs(rd-ra-rb)<=10
        print(f"p={p}, unspliced ranks={ra,rb}, spliced ranks={rc,rd}")
