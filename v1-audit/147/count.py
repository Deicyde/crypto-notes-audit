"""Finite checks, Python 3.10+."""
from itertools import combinations, product
from math import prod

def paired(n):
    N=1<<n
    masks=[(1<<b,sum(1<<x for x in range(N) if not x>>b&1)) for b in range(n)]
    def unate(f):
        for step,mask in masks:
            delta=(f ^ (f>>step)) & mask
            if f & delta not in (0,delta):
                return False
        return True
    # For n=3,4 a free edge is the required size.
    edges=[(1<<x)|(1<<(x+step)) for step,mask in masks for x in range(N) if mask>>x&1]
    sig=[sum(1<<j for j,m in enumerate(edges) if f&m in (0,m))
         for f in range(1<<N) if unate(f)]
    assert all(x&y for x in sig for y in sig)
    print(n,'variables:',len(sig),'unate functions,',len(sig)**2,'ordered pairs covered')

def limit(s,d):
    p=(s-d+1)//2
    return 2**(s-2*p)*3**p-1

def capacity(s,d):
    a,b=divmod(s-1,d-1)
    return 2*(a+1)**(d-1-b)*(a+2)**b

def circuit(count,radices):
    tests=[]
    for j,r in enumerate(radices):
        place=prod(radices[j+1:])
        rem=count-sum(v*w for v,w in tests)
        assert 0<=rem<place*r
        tests.extend((int(rem>=t*place),place) for t in range(1,r))
    return tests[-1][0]

for n in (3,4):
    paired(n)
for s in range(2,13):
    n=2**s-1
    for d in range(2,s+1):
        assert capacity(s,d)-1<=limit(s,d)
        if d in (s,s-1):
            assert capacity(s,d)-1==limit(s,d)
    assert all(circuit(i,[2]*s)==i%2 for i in range(n+1))
    for j in range(1,s+1):
        for i in range(1,j):
            h,r=2**(s-i),2**(s-j)
            x,y=r,h+r-1
            assert y-x==h-1 and y<=n
            assert [a for a in range(1,j+1) if (x^y)>>(s-a)&1]==[i,j]
    assert sum(n+2**s-2**(s-j+1) for j in range(1,s+1))==(2*n+1)*s-2*n
for n in (3,7):
    m=n//2
    choices=[]
    for signs in range(1<<n):
        values={}
        ok=True
        for free in combinations(range(n),m):
            F=sum(1<<i for i in free)
            x=F
            while True:
                v=((~(x^signs))&F).bit_count()>m//2
                if values.setdefault(x,v)!=v:
                    ok=False
                if not x:
                    break
                x=(x-1)&F
        if ok:
            choices.append(signs)
    assert choices==[0,(1<<n)-1]
    print('n',n,'consistent second gate orientations',choices)
assert limit(11,4)==647 and limit(12,4)==1295
assert capacity(21,4)==896 and capacity(22,4)==1024
assert all(circuit(i,[8,8,8,2])==i%2 for i in range(1024))
print('999 bits at depth 4: 12..22 gates, exactly 22 with common input orientation')
print('Binary counts and previous-wire comparisons checked through 4095 bits')
