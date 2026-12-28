"""Exact arithmetic for the unconditional optimization in Law.md."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from functools import lru_cache

P = F(63,64)

@lru_cache(None)
def q(j):
    return F(1,2**j-1)

@lru_cache(None)
def mu(j):
    return j-1+j*q(j)

def solve(m):
    b = F(2,63*m)
    j0 = 1
    while q(j0)>b:
        j0 += 1
    c = F(m-1,2)
    h = lambda j: mu(j)*(1+c*q(j))
    end = int(1+2*h(j0+1))
    choices = [(h(j),((j,F(1)),)) for j in range(j0,end+1)]
    for i in range(1,j0):
        for j in range(j0,end+1):
            w = (q(i)-b)/(q(i)-q(j))
            if w<1:
                choices.append(((1-w)*h(i)+w*h(j),((i,1-w),(j,w))))
    cost, mix = min(choices)
    used = sum(q(j)*w for j,w in mix)
    assert used<=b and sum(w for _,w in mix)==1
    assert cost==sum(h(j)*w for j,w in mix)
    # Independently certify the minimum by a line below all (q,h).
    lam = max([F(0)]+[(cost-h(i))/(q(i)-b) for i in range(1,j0)])
    assert lam>=0 and lam*(used-b)==0 and lam<=2*h(j0+1)/b
    assert all(h(j)+lam*(q(j)-b)>=cost for j in range(1,end+1))
    assert end+1-1>2*h(j0+1)
    return P*m*cost, mix, used, lam

def materialize(m,mix,cost):
    points = {}
    for j,w in mix:
        for k in product(range(1,j+1), repeat=m):
            mass = P*w*q(j)**m*2**(sum(k)-m)
            points[k] = points.get(k,0)+mass
    for k,v in list(points.items()):
        for i,x in enumerate(k):
            if x==1:
                z=k[:i]+(0,)+k[i+1:]
                assert z not in points
                points[z]=v/2
    remaining=1-sum(points.values())
    assert remaining>=0
    if remaining:
        z=(0,)*m
        points[z]=points.get(z,0)+remaining
    assert sum(points.values())==1
    assert sum(v for k,v in points.items() if all(k))==P
    for k,v in points.items():
        if all(k):
            for i,x in enumerate(k):
                assert v<=2*points[k[:i]+(x-1,)+k[i+1:]]
    assert sum(sum(k)*v for k,v in points.items()) == cost
    return len(points)

def lower_sets(cap):
    tested=0
    for increasing in combinations_with_replacement(range(cap+1),cap):
        if increasing[-1]==0:
            continue
        rows=increasing[::-1]
        cols=[sum(r>=i for r in rows) for i in range(1,cap+1)]
        mass=sum((2**r-1)*2**i for i,r in enumerate(rows))
        # Counts with exponent one, first moments, and cross moments.
        def stats(lengths):
            one=2**lengths[0]-1
            moment=sum((i+1)*(2**r-1)*2**i for i,r in enumerate(lengths))
            cross=sum((i+1)*2**i for i,r in enumerate(lengths) if r)
            return one,moment,cross
        a,s,x=stats(rows)
        b,t,y=stats(cols)
        assert x*mass>=b*s and y*mass>=a*t
        assert (x*mass==b*s and y*mass==a*t)==(mass==a*b)
        tested+=1
    print("Weighted nonempty lower sets checked at cap",cap,":",tested)

if __name__=='__main__':
    lower_sets(8)
    for m in (1,2,3,4,5,8,16,64,1024,2**32,2**61,2**62,2**128):
        cost,mix,used,lam=solve(m)
        print("m =",m,"cutoffs",tuple(j for j,_ in mix),"tight",used==F(2,63*m),
              "cost per coordinate x 10^6 rounded down",int(cost*10**6/m))
        if m==3:
            assert mix==((6,F(65,192)), (7,F(127,192)))
            assert cost==F(2918059,170688) and lam==F(308971,2667)
            mean=sum(mu(j)*w for j,w in mix)
            separate=P*m*mean*(1+used*F(m-1,2))
            assert separate==F(68951,4032)
            assert separate-cost==F(325,64008)
            assert q(7)<used<q(6) and lam>0
            print("  dual multiplier",lam,"independent cutoffs",separate,"excess",separate-cost)
        if m<=4:
            print("  weights",','.join(str(w) for _,w in mix),"cost",cost,"atoms",materialize(m,mix,cost))
