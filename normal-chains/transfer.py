"""Small nonabelian finite checks for Two.md, using only Python's standard library."""
from itertools import product
from collections import deque
if not __debug__:
    raise RuntimeError("Use Python without optimization.")


class Heisenberg:
    def __init__(self,p):
        self.p=p
        self.one=(0,0,0)
    def mul(self,g,h):
        x,y,z=g
        a,b,c=h
        return ((x+a)%self.p,(y+b)%self.p,(z+c+x*b)%self.p)
    def inv(self,g):
        x,y,z=g
        return (-x%self.p,-y%self.p,(x*y-z)%self.p)


class Wreath:
    """Functions on a cyclic group with generator acting by s -> s+1."""
    def __init__(self,G,n):
        self.G=G
        self.n=n
        self.one=((G.one,)*n,0)
        self.shift=(self.one[0],1)
    def mul(self,l,r):
        f,a=l
        g,b=r
        return (tuple(self.G.mul(x,g[(i+a)%self.n]) for i,x in enumerate(f)),(a+b)%self.n)
    def inv(self,l):
        f,a=l
        return (tuple(self.G.inv(f[(i-a)%self.n]) for i in range(self.n)),-a%self.n)
    def constant(self,g):
        return ((g,)*self.n,0)
    def primitive(self,g):
        # [primitive(g), shift] equals the constant function g if g^n=1.
        seq=[]
        u=self.G.one
        for _ in range(self.n):
            seq.append(u)
            u=self.G.mul(u,self.G.inv(g))
        assert u==self.G.one
        return (tuple(seq),0)


def comm(G,x,y):
    return G.mul(G.mul(x,y),G.inv(G.mul(y,x)))


def rank(rows,p):
    pivots={}
    for row in rows:
        while row:
            j=max(row)
            if j not in pivots:
                z=pow(row[j],-1,p)
                pivots[j]={c:a*z%p for c,a in row.items()}
                break
            b=row[j]
            for c,a in pivots[j].items():
                v=(row.get(c,0)-b*a)%p
                if v: row[c]=v
                else: row.pop(c,None)
    return len(pivots)


def test(p):
    G=Heisenberg(p)
    generators=[(1,0,0),(0,1,0)]
    assert comm(G,*generators)==(0,0,1)
    W=Wreath(G,p)
    a=W.shift
    bs=[W.primitive(g) for g in generators]
    assert [comm(W,b,a) for b in bs]==[W.constant(g) for g in generators]
    V=Wreath(W,p)
    y=V.shift
    letters=[V.primitive(g) for g in [a]+bs]+[y]
    assert [comm(V,c,y) for c in letters[:-1]]==[V.constant(g) for g in [a]+bs]
    M=p
    while M<=8:
        M*=p
    P=Wreath(V,M)
    t=P.shift
    x=(tuple(letters)+tuple([V.one]*(M-len(letters))),0)
    xs=[x]
    for i in range(3):
        xs.append(P.mul(P.mul(t,xs[-1]),P.inv(t)))
    hs=[comm(P,comm(P,xs[i],xs[3]),comm(P,xs[0],xs[3])) for i in (1,2)]
    def lift(g):
        return ((V.constant(W.constant(g)),)+(V.one,)*(M-1),0)
    assert hs==[lift(g) for g in generators]
    words={G.one:P.one}
    queue=deque([G.one])
    while queue:
        g=queue.popleft()
        for s,h in zip(generators,hs):
            j=G.mul(g,s)
            value=P.mul(words[g],h)
            assert value==lift(j)
            if j not in words:
                words[j]=value
                queue.append(j)
            else:
                assert value==words[j]
    n=p**3
    assert len(words)==len(set(words.values()))==n
    assert set(words)==set(product(range(p),repeat=3))
    # Three actual left cosets in the two-generator image.
    rows=[]
    seen=set()
    base=P.one
    for j in range(3):
        subset=[P.mul(base,h) for h in words.values()]
        assert set(subset).isdisjoint(seen)
        current={v:len(seen)+i for i,v in enumerate(subset)}
        seen.update(subset)
        for v in subset:
            row={}
            for i,h in enumerate(hs):
                right=current[P.mul(v,h)]
                assert current[v]!=right
                row[(i,current[v])]=1
                row[(i,right)]=p-1
            rows.append(row)
        base=P.mul(base,t)
    for copies in (1,2,3):
        count=n*copies
        d=2*count-rank([r.copy() for r in rows[:count]],p)
        assert d==(n+1)*copies
    # Nested quotients of the subgroup obtained by deleting the center
    # and then retaining only the first cyclic factor.
    for keep in (1,2,3):
        for g in words:
            for h in words:
                ga,ha=g[:keep]+(0,)*(3-keep),h[:keep]+(0,)*(3-keep)
                assert G.mul(g,h)[:keep]==G.mul(ga,ha)[:keep]
    print(f"p={p}, cyclic shift length={M}, subgroup order={n}, subgroup transitions={2*n}")
    print(f"Nested subgroup images {p}, {p*p}, {n}. Both commutators at the intended coordinate only.")
    print(f"Nullity on 1, 2, 3 left cosets: {n+1}, {2*(n+1)}, {3*(n+1)}. Normalized = {n+1}/{n}.")


for prime in (2,3,5):
    test(prime)
