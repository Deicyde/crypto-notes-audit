"""Exact checks of the partner map and actual directional influences."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Enable assertions")

def values(k):
    a,b,c=k[:3]
    return 2**b*9**c, (-3)**a*(-6)**b

def norm(k):
    x,y=values(k)
    return 4*(x*x+y*y)

def lower(k,j):
    return k[:j]+(k[j]-1,)+k[j+1:]

def score(k):
    return tuple(w*w*norm(lower(k,j)) for j,w in enumerate((-4,-8,-8,0,0)))

def weight(k):
    return 2**sum(max(0,j-1) for j in k)

a,b=(2,1,3,1,1),(1,2,3,1,1)
assert lower(a,0)==lower(b,1)==(1,1,3,1,1)
for k in (a,b):
    h=score(k)
    assert h[0]==h[1]==max(h) and h[0]>h[2]
    assert max(h)>=8*norm(k)
    print("Tie",k,"squared scores",h,"threshold",8*norm(k))
seen=set()
ties=0
for k in product(range(1,10),repeat=5):
    h=score(k)
    if max(h)<8*norm(k):
        continue
    ties+=h.count(max(h))>1
    q=lower(k,h.index(max(h)))
    assert q not in seen
    seen.add(q)
    assert weight(k)<=2*weight(q)
    x,y=values(q)
    assert 7*2*(x-y)**2>=4*(x*x+y*y)
print(f"{9**5} positive vectors, {len(seen)} exceptional, {ties} tied, {len(seen)} distinct chosen partners")
for r in range(1,13):
    m=2**r
    A=r+6
    ans=Q(0)
    for j in range(1,A+1):
        f=[(4*i-2*r+1)**j for i in range(r+1)]
        inf=Q(2*sum(comb(r-1,i)*(f[i]-f[i+1])**2 for i in range(r)),
              sum(comb(r,i)*f[i]**2 for i in range(r+1)))
        if j>r: assert inf>=Q(2,5)
        ans+=Q(2**(j-1),2**A)*inf
    # Per direction after discarding non-positive vectors, without renormalizing.
    ans*=Q(2**A-1,2**A)**(m-1)
    assert ans>=Q(61,160)
    print(f"m={m}, n={m*r}, influence per direction >= {int(ans*10000)}/10000")
