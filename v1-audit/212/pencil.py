"""Rational ranks of the degree-one and degree-two relation spaces."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, islice
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")

def rank(rows):
    pivots = {}
    for row in rows:
        r = {j:Q(x) for j,x in enumerate(row) if x}
        while r:
            k = min(r)
            t = r[k]
            if k not in pivots:
                pivots[k] = {j:x/t for j,x in r.items()}
                break
            for j,x in pivots[k].items():
                u = r.get(j,0)-t*x
                if u:
                    r[j] = u
                else:
                    r.pop(j,None)
    return len(pivots)

def pencil(n,s):
    def unit(i):
        return tuple(int(i==j) for j in range(n))
    x = [unit(i) for i in range(n)]
    def add(*rows):
        return tuple(map(sum,zip(*rows)))
    def times(t,row):
        return tuple(t*a for a in row)
    def prod(f,g):
        return tuple(f[i]*g[j]+(f[j]*g[i] if i!=j else 0)
                     for i,j in combinations_with_replacement(range(n),2))
    edges = list(islice(combinations(range(n-4),2),n-2))
    assert len(edges)==n-2
    roots = x+[add(x[i],x[j]) for i,j in edges]
    b = [add(x[n-3+i], times(-1,x[n-4]),times(-1,x[i])) for i in range(3)]
    extra = add(times(1-s,add(*b)), times(s,b[0]))
    linear = [times(s,b[0]), times(s,b[1])]
    squares = [prod(times(1-s,f),times(1-s,f)) for f in roots]
    def h2(forms):
        rows = squares + [prod(f,g) for f in forms for g in x]
        return comb(n+1,2)-rank(rows)
    return n-rank(linear), h2(linear), h2(linear+[extra])

# (dimension before in degree 1, before in degree 2, after in degree 2)
for n in (8,9,10,11,12,15,20):
    b = comb(n-1,2)
    left = pencil(n,Q(0))
    right = pencil(n,Q(1))
    assert left == (n,b+1,b+1-n)
    assert right == (n-2,b,b)
    for a,d,c in (left,right):
        assert d<=a+c
    a,d,c = map(min,zip(left,right))
    assert d-(a+c)==1
    target = (n-2, b-2*n+2, comb(n-2,2)-2*n+2)
    assert target[2]>0 and target[1]==target[0]+target[2]
    tests = [Q(-3),Q(-1,3),Q(1,2),Q(7,9),Q(2)]
    for s in tests:
        assert pencil(n,s)==target
    print('n',n,'A',left,'B',right,'endpoint deficit',d-a-c,'mixed',target)
print('exact rational tests per dimension:',2+len(tests))
