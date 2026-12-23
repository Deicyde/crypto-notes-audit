"""Exact fixed-dimension check of a bounded variant of a classical simplex cycle."""
from collections import deque
from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without optimization")


def unit(i,n=4):
    return tuple(F(i==j) for j in range(n))


def scaled(s,x):
    return tuple(s*z for z in x)


def dot(x,y):
    assert len(x)==len(y)
    return sum(u*v for u,v in zip(x,y))


def plus(x,y):
    return tuple(u+v for u,v in zip(x,y))


def rref(rows,columns):
    m=[list(map(F,row)) for row in rows]
    pivots=0
    for j in columns:
        i=next((i for i,row in enumerate(m) if i>=pivots and row[j]),None)
        if i is None:
            continue
        m[pivots],m[i]=m[i],m[pivots]
        p=m[pivots]=[x/m[pivots][j] for x in m[pivots]]
        for i,row in enumerate(m):
            if i!=pivots:
                m[i]=list(plus(row,scaled(-row[j],p)))
        pivots+=1
    return m,pivots


def rank(rows):
    return rref(rows,range(4))[1]


objective=scaled(F(1,18),(10,-57,-9,-24))
v=(1,0,1,0)
origin=(0,)*4
rhs=(0,0,F(1,18),3)
A=[scaled(F(1,2),(1,-11,-5,18)),scaled(F(1,2),(1,-3,-1,2)),scaled(F(1,18),unit(0)),(1,1,1,1)]


def simplex(A):
    # Dantzig entering, ties on either side go to the smallest variable index.
    rows=[tuple(row)+unit(i)+(rhs[i],) for i,row in enumerate(A)]
    c=objective+(0,)*4
    basis=list(range(4,8))
    for t in range(7):
        m,r=rref(rows,basis)
        assert r==4
        basic={x:row[-1] for x,row in zip(basis,m)}
        x=tuple(basic.get(i,F(0)) for i in range(8))
        assert all(z>=0 for z in x) and dot(c,x)==0 and x[:4]==origin
        if t==6:
            assert basis==list(range(4,8))
            return
        reduced=[c[j]-sum(c[b]*row[j] for b,row in zip(basis,m)) for j in range(8)]
        entering=max(range(8),key=reduced.__getitem__)
        assert reduced[entering]>0
        ratio,leaving,i=min((row[-1]/row[entering],b,i) for i,(b,row) in
                            enumerate(zip(basis,m)) if row[entering]>0)
        print('Basis',tuple(b+1 for b in basis),'enter',entering+1,'leave',leaving+1,'gain',reduced[entering],'step',ratio)
        assert ratio==0
        basis[i]=entering


def geometry():
    # Include the four nonnegativity constraints as scaled facet forms.
    rows=A+[scaled(-a,unit(j)) for j,a in enumerate((1,F(30,18),1,F(42,18)))]
    bound=rhs+(0,)*4
    points=set()
    for ids in combinations(range(8),4):
        m,r=rref([rows[i]+(bound[i],) for i in ids],range(4))
        if r==4:
            x=tuple(row[-1] for row in m)
            if all(dot(row,x)<=b for row,b in zip(rows,bound)):
                points.add(x)
    def dim(pts):
        x=next(iter(pts))
        return rank([plus(y,scaled(-1,x)) for y in pts])
    def active(x):
        return frozenset(i for i,row in enumerate(rows) if dot(row,x)==bound[i])
    assert dim(points)==4 and v in points and origin in points
    assert all(dim([x for x in points if i in active(x)])==3 for i in range(8))
    assert len({frozenset(x for x in points if i in active(x)) for i in range(8)})==8
    assert tuple(sum(rows[i][j] for i in active(v)) for j in range(4))==objective
    assert dot(objective,v)==F(1,18)
    assert all(dot(objective,x)<dot(objective,v) for x in points-{v})
    graph={x:set() for x in points}
    for x,y in combinations(points,2):
        if rank([rows[i] for i in active(x)&active(y)])==3:
            graph[x].add(y)
            graph[y].add(x)
    assert v in graph[origin]
    print(f'4-polytope, {len(points)} vertices, {sum(map(len,graph.values()))//2} edges, 8 distinct facets.')
    print('Tight rows at zero:',sorted(i+1 for i in active(origin)))
    print('Tight rows at unique maximizer:',sorted(i+1 for i in active(v)))
    print('Their sum equals the objective. Maximum = 1/18. Distance from zero = 1.')
    # Reproduce the graph labels, distance layers, and all common-face walks.
    faces={x:{frozenset(t) for k in range(5) for t in combinations(active(x),k)
              if rank([rows[i] for i in t])==k} for x in points}
    def distances(start):
        dist={start:0}
        queue=deque([start])
        while queue:
            x=queue.popleft()
            for y in graph[x]-dist.keys():
                dist[y]=dist[x]+1
                queue.append(y)
        assert len(dist)==len(points)
        return dist
    diameter=0
    for t in points:
        c=tuple(sum(rows[i][j] for i in active(t)) for j in range(4))
        for x in points-{t}:
            # Stronger than separate subsets: preserve every common tight row.
            assert any(active(t)&active(x)<=active(w) and dot(c,x)<dot(c,w) for w in graph[x])
        dist=distances(t)
        diameter=max(diameter,max(dist.values()))
        seen=set()
        layers=[]
        for i in range(max(dist.values())+1):
            layer=set().union(*(faces[x] for x in points if dist[x]==i))
            maxima={T for T in layer if not any(T<U for U in layer)}
            assert maxima and all(len(T)==4 for T in maxima) and seen.isdisjoint(maxima)
            seen.update(maxima)
            layers.append(layer)
        for i,j,k in combinations(range(len(layers)),3):
            assert layers[i]&layers[k] <= layers[j]
    print(f'Diameter {diameter}. All {len(points)} distance layer systems and {len(points)*(len(points)-1)} strictly improving common-face steps verified.')


if __name__=='__main__':
    geometry()
    simplex(A)
    print('Returned to initial basis after 6 pivots, never leaving zero.')
