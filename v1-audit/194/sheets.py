"""Orbit classification and a direct check on the lifted cellular differential."""
from fractions import Fraction as Q

a, b, u, v, t = [tuple(map(int,s)) for s in
    ("10543276", "46570213", "37261504", "01423675", "01237546")]
def mul(g,h):
    return tuple(g[i] for i in h)
def inv(g):
    return tuple(g.index(i) for i in range(len(g)))
def ident(n):
    return tuple(range(n))
def prod(*gens):
    x = ident(len(gens[0]))
    for g in gens:
        x = mul(x,g)
    return x
def closure(unit, gens):
    seen, todo = {unit}, [unit]
    while todo:
        h = todo.pop()
        for g in gens:
            f = mul(g,h)
            if f not in seen:
                seen.add(f)
                todo.append(f)
    return frozenset(seen)
def subgroups(group):
    zero = ident(len(next(iter(group))))
    triv = frozenset({zero})
    seen, todo = {triv}, [triv]
    while todo:
        h = todo.pop()
        for g in group-h:
            k = closure(zero,h|{g})
            if k not in seen:
                seen.add(k)
                todo.append(k)
    return seen
def table(x,y,s,r,is_A):
    group = closure(ident(8), [x,y])
    assert len(group) == (6 if is_A else 24)
    rows = set()
    subs = subgroups(group)
    for h in subs:
        cosets = list({frozenset(mul(g,k) for k in h) for g in group})
        m = len(cosets)
        def moved(g):
            return sum(mul(g,next(iter(q))) not in q for q in cosets)
        c, j = moved(s)//3,moved(r)
        assert moved(s)==3*c
        if is_A:
            assert m-j//2-1==c
        else:
            assert 5*j <= 8*(m-1-c) <= 5*m
        rows.add((m,c,j,m-1-c))
    print('A' if is_A else 'B', 'order',len(group),'subgroups',len(subs),
          '(size, u triples, moved by a or z, size-1-triples)',sorted(rows))
    return rows

words = [(1,2,1,-2,-1,-2), (3,4,3,-4,-3,-4), (3,2,-1),
         (5,1,-5,-4,-3,-4,-3,-4,-3), (1,1)]
def check(gens, expected, direct):
    n = len(gens[0])
    assert all(sorted(g)==list(range(n)) for g in gens)
    p = dict(enumerate(gens,1))
    p.update({-k:inv(g) for k,g in list(p.items())})
    seen = {0}
    while True:
        more = {g[i] for i in seen for g in gens} - seen
        if not more: break
        seen.update(more)
    assert len(seen)==n
    pivots={}
    for i,w in enumerate(words):
        for pt in range(n):
            start=pt
            col={}
            for k in reversed(w):
                end=p[k][pt]
                row=(abs(k),pt if k>0 else end)
                col[row]=col.get(row,0)+(1 if k>0 else -1)
                pt=end
            assert pt==start
            if i==4 or not direct:
                continue
            col={r:Q(x) for r,x in col.items() if x}
            while col:
                r=min(col)
                y=col[r]
                if r not in pivots:
                    pivots[r]={s:x/y for s,x in col.items()}
                    break
                for s,x in pivots[r].items():
                    col[s]=col.get(s,0)-x*y
                    if not col[s]: del col[s]
    if direct:
        assert 4*n-len(pivots)==expected
        return (n, len(pivots), expected)

def lower(n):
    if n==8: return (a,b,u,v,t)
    def ext(g): return g+tuple(range(8,n))
    h=list(ident(n))
    h[5],h[8]=8,5
    aa=prod(h,ext(a),h)
    rest=[5,*range(9,n)]
    rotation=list(ident(n))
    for i,j in zip(rest,rest[1:]+rest[:1]): rotation[i]=j
    return (aa, prod(inv(ext(u)),aa), ext(u),ext(v),prod(ext(t),h,rotation))
def upper(k):
    return tuple(tuple(8*((i+int(j==4))%k)+g[x] for i in range(k) for x in range(8))
                 for j,g in enumerate((a,b,u,v,t)))
def cyclic(n):
    return (ident(n),)*4+(tuple(range(1,n))+(0,),)

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Checks require assertions")
    z=prod(u,v,u,v,u,v)
    assert prod(a,inv(b))==u and prod(t,a,inv(t))==z
    table(a,b,u,a,True)
    assert table(u,v,u,z,False)=={(1,0,0,0),(3,1,0,1),(4,1,0,2),(6,2,0,3),
                                   (8,2,8,5),(12,4,0,7),(24,8,24,15)}
    print("Direct checks (sheets, rank of 4-relator boundary over Q, nullity)")
    for name,gen,start,stop,rank in [('cyclic',cyclic,1,12,lambda _:0),
               ('lower',lower,8,16,lambda _:5),('upper',upper,1,4,lambda k:5*k)]:
        print(name,[check(gen(k),rank(k),True) for k in range(start,stop+1)])
