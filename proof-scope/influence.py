"""Integer checks of the paired cuts, with independent cube and binomial sums."""
from fractions import Fraction as Q
from itertools import product
from math import comb

def cube(r,L,d,ks):
    n=1+r*(1+L)
    points=list(product((-1,1),repeat=n))
    def forms(x):
        a=[]
        for g in range(r):
            i=1+g*(1+L)
            b=x[i]
            a.extend((d*(x[0]+b)+sum(x[i+1:i+L+1]),b))
        return a
    values=[forms(x) for x in points]
    assert all(all(row) for row in values)
    polys=[]
    for row in values:
        p=1
        for form,k in zip(row,ks):p*=form**k
        polys.append(p)
    norm=sum(p*p for p in polys)
    mn=n
    incid=0
    masks=set()
    private=set()
    diff=[0]*n
    for i,p in enumerate(polys):
        count=0
        for j in range(n):
            z=i^(1<<(n-1-j))
            diff[j]+=(p-polys[z])**2
            ids=tuple(a for a,(x,y) in enumerate(zip(values[i],values[z])) if x*y<0)
            count+=bool(ids)
            if len(ids)==1:private.add(ids[0])
            if j==0:masks.add(ids)
        mn=min(mn,count)
        incid+=count*p*p
    assert mn==r and len(masks)==2**r and len(private)==2*r
    assert Q(incid,norm)<=r+1+Q(r,L)
    for g in range(r):
        exact=tail(L,d,ks[2*g])
        for i in range(2+g*(1+L),2+g*(1+L)+L):assert Q(diff[i],norm)==exact
    return [[x>0 for x in row] for row in values]

def tail(L,d,k):
    # Fix s=+1 by antipodal symmetry. Sum over the other L-1 bits.
    num=den=0
    for b in (1,-1):
        for j in range(L):
            u=(1+b)*d+2*j-L+1
            x,y=(u-1)**k,(u+1)**k
            c=comb(L-1,j)
            num+=2*c*(x-y)**2
            den+=c*(x*x+y*y)
    return Q(num,den)

def checks():
    for r,L in ((1,3),(2,3),(3,3),(1,7)):
        ks=tuple(v for g in range(r) for v in (L+g,1+g%2))
        assert cube(r,L,L,ks)==cube(r,L,L**3,ks)
        print(f'r={r}, L={L}: all {2**(1+r*(L+1))} sign vectors matched, {2**r} shared cut patterns, {2*r} private cuts, minimum {r}')
    for L in (3,5,7,9,15,31,63,127,255):
        # The source's law, with A=ceil(log2(64*2*r))=L+7.
        A=L+7
        weights=[1]+[1<<(j-1) for j in range(1,A+1)]
        assert sum(weights)==2**A
        assert all(weights[k]<=2*weights[k-1] for k in range(1,A+1))
        assert 2*(2**L)*64<=2**A
        # Round only when displaying certified enclosing intervals.
        vals=[]
        for i,d in enumerate((L,L**3)):
            lower=0
            for k,w in enumerate(weights):
                a=tail(L,d,k)
                if i==0 and k>=L: assert a>=Q(2,17)
                if i==1:assert a<=Q(4*k,L**3)+Q(4,L**4)
                lower+=w*(a*10**12//1)
            z=lower*L//(2**A)
            vals.append((z,z+L+1))
        (h,_),(_,l)=vals
        assert h>l
        print(f'L={L}: mean tail influence per group, high >={(h)}/10^12 and low <{l}/10^12')
    print('All direct cube checks and per-coordinate bounds passed.')

if __name__=='__main__':checks()
