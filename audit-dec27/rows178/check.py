"""Independent finite checks for the row algorithm in note 178."""
from collections import Counter
from itertools import permutations, product
from math import factorial, prod

def graphs(n):
    arcs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    for m in range(1<<len(arcs)):
        rows=[set() for _ in range(n)]
        for k,(i,j) in enumerate(arcs):
            if m>>k&1:
                rows[i].add(j)
        yield tuple(frozenset(x) for x in rows)

def forward(X,v):
    R=frozenset([v])
    while True:
        S=R.union(*(X[i] for i in R))
        if S==R:
            return R
        R=S

def directed(n):
    vs=range(n)
    P=list(permutations(vs))
    cases=wrong=bad_targets=0
    gs=[(G,[forward(G,v) for v in vs]) for G in graphs(n)]
    for Y,ry in gs:
        disjoint=all(not a&b or a==b for a in ry for b in ry)
        bad=False
        for X,rx in gs:
            for g in P:
                ok=[frozenset(g[b] for b in X[i])==Y[g[i]] for i in vs]
                global_match=True
                for v in vs:
                    image=frozenset(g[b] for b in rx[v])
                    good=all(ok[a] for a in rx[v])
                    exists=False
                    for w in vs:
                        matched=image==ry[w] and all((b in X[a])==(g[b] in Y[g[a]]) for a in rx[v] for b in rx[v])
                        assert matched==(good and ry[g[v]]==ry[w])
                        if matched!=(good and g[v] in ry[w]):
                            wrong+=1
                            bad=True
                        cases+=1
                        exists|=matched
                    global_match&=exists
                assert global_match==all(ok)
        assert bad != disjoint
        bad_targets+=bad
    print(f'n={n}, {cases} local tests. The unfiltered rule failed {wrong} times on {bad_targets} targets. The filtered rule and componentwise equivalence always held.')

def kernels(n):
    V=frozenset(range(n))
    P=list(permutations(range(n)))
    total=0
    sets=[frozenset(j for j in V if mask>>j & 1) for mask in range(1<<n)]
    fixed={R:[p for p in P if all(p[i]==i for i in R)] for R in sets}
    for X in graphs(n):
        for R in sets:
            cells=Counter(frozenset(i for i in R if j in X[i]) for j in V-R)
            fresh=sorted(R.union(*(X[i] for i in R))-R)
            kernel=[p for p in fixed[R] if all(all(p[j] in X[i] for j in X[i]) for i in R)]
            assert len(kernel)==prod(factorial(m) for m in cells.values())
            action={tuple(p[j] for j in fresh) for p in kernel}
            assert len(action)==prod(factorial(m) for c,m in cells.items() if c)
            total+=1
    print(f'{n} vertices, {total} graph and row-set pairs. Full and induced kernel orders matched in every case.')

def width(X):
    R={0}
    widths=[]
    while len(R)<len(X):
        fresh=set().union(*(X[i] for i in R))-R
        assert fresh
        counts=Counter(frozenset(i for i in R if j in X[i]) for j in fresh)
        widths.append(max(counts.values()))
        R.update(fresh)
    return max(widths)

def tree(h):
    n=(1<<(h+1))-1
    X=[set() for _ in range(n)]
    for i in range(1,n):
        j=(i-1)//2
        X[i].add(j)
        X[j].add(i)
    return X,list(range((1<<h)-1,n))

for n in range(1,4):
    directed(n)
kernels(4)
for bits in product(range(2),repeat=6):
    X,L=tree(2)
    for flag,(u,v) in zip(bits,[(u,v) for u in L for v in L if u<v]):
        if flag:
            X[u].add(v)
            X[v].add(u)
    assert width(X)==2
X,L=tree(8)
for i in L:
    X[i].update(set(L)-{i})
assert width(X)==2 and max(map(len,X))==256
print('Binary tree with all 64 leaf graphs at height 2 passed. At height 8 with a leaf clique, degree 256 and rooted multiplicity 2.')
