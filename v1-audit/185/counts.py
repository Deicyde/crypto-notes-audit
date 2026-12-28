"""Count zero trace functions directly, then check the exact size formulas."""
from fractions import Fraction as R
from itertools import product
from functools import lru_cache
from math import comb

def rates(q):
    t = R(1,q)
    def pi(u,j):
        return (1-t)**j - int(j==u)*(-t)**j
    def psi(u,v,m):
        return t+(1-t)*sum((-1)**j*comb(m,j)*pi(u,j)*pi(v,j) for j in range(m+1))
    text = 3*t*psi(3,4,3) - t*t*(psi(3,3,3)+2*psi(3,3,2)) + t**3*psi(3,3,2)
    r,s = 1-(1-t)**3, 1-(1-t)**2
    formal = t*(r*r+(q//2-1)*((1-r)/(q-1))**2)+(1-t)*s*(2*t*r-t*t)
    delta = (1-t)*(text-formal)/4096
    p = 5-33*t+71*t**2-65*t**3+22*t**4+2*t**5
    assert delta == t*t*(1-t)**2*p/8192
    return text,formal,delta

def enumerate_field(q):
    # Use the prime field or the basis 1,w with w^2=w+1.
    K = range(q)
    def mul(a,b):
        c = (a if b&1 else 0) ^ (a<<1 if b&2 else 0)
        return c^7 if c&4 else c
    def trace(a):
        return a if q==2 else a^mul(a,a)
    def triple(x,y,z):
        return mul(x,mul(y,z))
    @lru_cache(None)
    def zeros(m,a,b,c):
        # For each scalar test every assignment to the first three letters.
        return tuple(int(all(trace(mul(u,mul(m,mul(r,s))^mul(a,r)^mul(b,v)^c))==0
                             for r,s,v in product(K,repeat=3))) for u in K if u)
    points = []
    for a,b,z in product(K,repeat=3):
        d = mul(a,b)^mul(z,z)
        points.append((1^a^b^d, a^d, b^d, d))
    assert set(points)=={(a,b,c,1^a^b^c) for a,b,c in product(K,repeat=3)}
    tally = [[0]*(q-1) for _ in range(4)]
    for x,y,z in product(points,repeat=3):
        i,b,c,d = [triple(x[j],y[j],z[j]) for j in K4]
        o = triple(x[0],y[1],z[2])
        candidates = [zeros(i,o,i^b^c,c^o)]
        for p in [1,2,3]:
            out = triple(x[0],y[p],z[0])
            candidates.append(zeros(i^b^c^d,0,i^b^c^d^out,out))
        for bucket,record in zip(tally,candidates):
            for j,v in enumerate(record):
                bucket[j]+=v
    P,L,_ = rates(q)
    for actual,want in zip(tally,[L,P,P,P]):
        assert all(R(n,q**9)==want for n in actual)
    print('q',q,'block triples',q**9,'formal, three printed auxiliaries',tally)
    print('conditional probabilities, printed and formal',P,L)

K4 = range(4)
for size in [2,4]:
    enumerate_field(size)
for j in [23,91,92,160]:
    q=4**j
    P,L,D=rates(q)
    assert R(1,4096*q*q)<D<R(1,1024*q*q)
    assert D.denominator==4096*q**9
    assert D.numerator>q**7
    gap=R(5609,2)*D
    two=R(5609,2)*(1-R(1,q))*(1-L)/4096
    assert R(68,100)<two<R(69,100)
    assert 0<gap<R(3,q*q)<R(1,2**89)
    assert R(1,2**66)+R(2**24+1,2**89)<two
    allowance = R(1,2**66)+R(2**24+1,2**89)
    wrong_cut = (1-R(1,q))**3/16384
    assert wrong_cut > 2**48 * allowance
    g = R(1,2**63)
    assert (1-100*g-R(1,2**43))/2-20*g > R(1,2)-R(1,2**43)
    print('j',j,'reduced denominator is 2^',D.denominator.bit_length()-1,
          'numerator bits',D.numerator.bit_length(),'two-slot shift',float(two))
for n in (510,1020,5610):
    for a in (0,1):
        inds = [k for k in range(n+1) if k%2!=a]
        assert len(inds)==n//2+a
        assert sum(n-i for i in inds)+R(comb(n,2),4)-R(a,2)==R(3*n*n-n,8)+a*R(n-1,2)
print('six gadget counts and shifts verified')
