"""Exact tests for two strengthened distance-histogram relaxations. Standard library only."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, isqrt
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


@lru_cache(None)
def K(n, j, w):
    return sum((-1)**i * comb(w, i) * comb(n-w, j-i)
               for i in range(max(0, w+j-n), min(j,w)+1))


def f(n, j, w):
    return F(K(n, j, w), comb(n, j))


def variation():
    count = 0
    for n in range(2, 61):
        order = [*range(1,n+1,2), *range(2,n+1,2)]
        for j in range(n+1):
            row = [f(n,j,w) for w in range(n+1)]
            assert sum(abs(a-b) for a,b in zip(row,row[2:])) <= F(28,5)
            assert sum(abs(row[a]-row[b]) for a,b in zip(order,order[1:])) <= F(38,5)
            if 0<j<n:
                for w in range(n-1):
                    assert row[w]-row[w+2]==F(4*j*(n-j),n*(n-1))*f(n-2,j-1,w)
            count += 1
    print(f"Variation and difference checks on {count} rows through length 60")


# Each tuple specifies length, distance, primal, nonnegative dual multipliers.
# The numbers are candidates only. Both sides of the bound are verified below.
cases = [
 (11,3,{0:1,3:'55/3',4:'110/3',5:'88/3',6:'88/3',7:'110/3',8:'55/3',11:1},
  {1:'55/7',2:'550/21',3:'330/7',4:'330/7',5:22,8:'55/7',9:'55/7',10:'22/7',11:'10/21'}),
 (18,7,{0:1,7:'1400/37',8:'1925/37',11:'1176/37',12:'686/37',13:'112/37',14:'40/37'},
  {1:'522/37',2:'1683/37',3:'2448/37',16:'459/37',17:'198/37',18:'29/37'}),
 (24,4,{0:1,4:506,6:'16192/3',8:31119,10:80960,12:'340676/3',14:80960,16:31119,18:'16192/3',20:506,24:1},
  {1:'253/13',2:'13915/78',3:'26565/26',4:'53130/13',5:'471086/39',6:'706629/26',
   7:'1225785/26',8:'817190/13',9:'817190/13',10:'572033/13',11:'52003/3',14:'408595/39',
   15:'245157/13',16:'245157/13',17:'168245/13',18:'168245/26',19:'61985/26',20:'24794/39',
   21:'1518/13',22:'345/26',23:'55/78'})]


def feasible(A, d):
    n=len(A)-1
    assert A[0]==1 and min(A)>=0 and not any(A[1:d])
    # Multiply out the generating functions independently.
    coeff=[F(0)]*(n+1)
    for w,a in enumerate(A):
        for r in range(w+1):
            for s in range(n-w+1):
                coeff[r+s]+=a*(-1)**r*comb(w,r)*comb(n-w,s)
    assert min(coeff)>=0 and coeff[0]==sum(A) and sum(coeff)==2**n
    return coeff


def rounded(A, d, m, q):
    n=len(A)-1
    ratio=F(m-1,sum(A)-1)
    out=[F(1)]+[F(0)]*n
    prefix=F(0)
    prev=0
    for w in [*range(1,n+1,2), *range(2,n+1,2)]:
        prefix+=ratio*A[w]*m/(2*q)
        current=int(prefix+F(1,2))
        out[w]=F(2*q*(current-prev),m)
        assert abs(out[w]-ratio*A[w])<=F(2*q,m)
        assert A[w] or out[w]==0
        prev=current
    assert sum(out)==m and all((a*m)%(2*q)==0 for a in out[1:])
    h=feasible(out,d)
    assert all((c*m).denominator==1 for c in h)
    return out,[int(c*m) for c in h]


def projections(n, m, b, U, A):
    # Each size is assigned to complementary masks in pairs. At the middle
    # level only one member of each complementary pair needs a value.
    c={0:m}
    L=2**b
    cap=m//(L*L)
    for j in range(1,n//2+1):
        k=2 if 2*j==n else 1
        assert U[j]==U[n-j] and U[j]%(k*L*L)==0
        rem=U[j]//(k*L*L)
        z=[]
        while rem:
            root=min(cap,isqrt(rem))
            z.append(L*root)
            rem-=root*root
        assert len(z)<=comb(n,j)//k and k*sum(v*v for v in z)==U[j]
        if j<=b:
            for T,v in zip(combinations(range(n),j),z):
                c[sum(1<<i for i in T)]=v
    assert U[0]==U[n]==m*m
    tables={0:{0:m}}
    for t in range(1,b+1):
        for group in combinations(range(n),t):
            masks=[sum(1<<i for i in part) for k in range(t+1) for part in combinations(group,k)]
            S=masks[-1]
            hist={}
            for x in masks:
                value=sum(c.get(T,0)*(-1)**((T&x).bit_count()) for T in masks)
                assert value>=0 and value%(1<<t)==0
                hist[x]=value>>t
            assert sum(hist.values())==m
            for i in group:
                r=1<<i
                for x,v in tables[S^r].items():
                    assert hist[x]+hist[x|r]==v
            tables[S]=hist
    for t in range(b+1):
        observed=[0]*(t+1)
        for S,hist in tables.items():
            if S.bit_count()!=t:
                continue
            for x,v in hist.items():
                for y,w in hist.items():
                    observed[(x^y).bit_count()]+=v*w
        wanted=[sum(m*a*comb(w,r)*comb(n-w,t-r) for w,a in enumerate(A)) for r in range(t+1)]
        assert observed==wanted
    print("Checked total projected distance counts for every table size")
    print(f"Checked all {len(tables)} tables on 0 through {b} positions and every one-position projection")
    print("Checked integer parity squares at all levels, with complementary masks paired")


variation()
for n,d,weights,y in cases:
    A=[F(weights.get(i,0)) for i in range(n+1)]
    feasible(A,d)
    M=sum(A)
    assert all(F(t)>=0 for t in y.values()) and 1+sum(map(F,y.values()))==M
    for w in range(d,n+1):
        assert sum(F(t)*f(n,j,w) for j,t in y.items())<=-1
    m=2*int((M-8)/2)
    assert m>=134 and M-m<10
    out,_=rounded(A,d,m,1)
    print(f"n={n} d={d} certified optimum={M}, rounded size={m}, loss={M-m}")
    if n==24:
        b=3
        Q=2**(2*b+1)
        m=2*Q*int((M-10*Q)/(2*Q))
        out,U=rounded(A,d,m,Q)
        assert not any(out[1::2])
        print(f"n={n} d={d} size with local tables={m}, pair unit={Q}")
        projections(n,m,b,U,out)
