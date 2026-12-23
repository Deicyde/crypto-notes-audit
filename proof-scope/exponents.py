"""Finite checks for the one-coordinate and full-law calculations."""
from fractions import Fraction as F
from itertools import product

def cutoff(m):
    t=1
    while 2*((1<<t)-1)<63*m:t+=1
    return t

def marginal(m):
    b=F(2,63*m)
    t=cutoff(m)
    p=[b*(1<<i) for i in range(t-1)]
    p.append(1-sum(p))
    assert all(a>0 for a in p)
    assert all(y<=2*x for x,y in zip(p,p[1:]))
    assert sum(p)==1
    assert all(sum(p[:i])==min(1,b*((1<<i)-1)) for i in range(1,t+1))
    return p

def mean(j):return F(j-1)+F(j,2**j-1)
def cost(j,b):return mean(j)+F(b,2*(2**j-1))

def weight_law(m,p):
    out={}
    for v in product(range(1,len(p)+1),repeat=m):
        w=F(63,64)
        for x in v:w*=p[x-1]
        out[v]=w
        for i,x in enumerate(v):
            if x==1:
                z=v[:i]+(0,)+v[i+1:]
                assert z not in out
                out[z]=w/2
    assert sum(out.values())==1
    for k,w in out.items():
        if min(k)>0:
            for i,x in enumerate(k):
                z=k[:i]+(x-1,)+k[i+1:]
                assert w<=2*out[z]
    positive=sum(w for k,w in out.items() if min(k)>0)
    assert positive==F(63,64)
    expected=sum(w*sum(k) for k,w in out.items() if min(k)>0)/positive
    assert expected==m*sum(j*w for j,w in enumerate(p,1))
    print(f'm={m} cutoff={len(p)} atoms={len(out)} positive expected sum={expected}')

def run():
    for m in (1,2,3,4):weight_law(m,marginal(m))
    for m in range(1,1025):marginal(m)
    for j in range(1,97):
        assert mean(j)*((1<<j)-1)==sum(i*(1<<(i-1)) for i in range(1,j+1))
        # Tie between consecutive candidates, then test the two neighbors.
        b=2*((1<<(j+1))-j-2)
        assert cost(j,b)==cost(j+1,b)
        assert cost(j,b-1)<cost(j+1,b-1) and cost(j,b+1)>cost(j+1,b+1)
    print('All marginal envelopes through m=1024 and all 96 adjacent ties verified.')
    for L in (128,256,512,1024,2048,4096):
        m=1<<L
        b=(m-1)*L
        j=1
        while 2*((1<<(j+1))-j-2)<b:j+=1
        assert 63*m<=2*(2**j-1)
        assert cost(j,b)<=min(cost(j-1,b),cost(j+1,b))
        actual=F(63,64)*mean(j)*(1+F(m-1,2*(2**j-1)))
        target=F(63,64)*cost(j,b)
        assert 0<=actual-target<F(L.bit_length(),L)*3
        coin=L+5+F(1,2**(L+6))
        residual=1-F(63,64)*(1+F(m,2*(2**j-1)))
        assert residual>=0
        print(f'log2(m)={L}: J={j}, cost per coordinate in [{int(actual*1000)},{int(actual*1000)+1})/1000, below paper law={actual<coin}')

if __name__=='__main__':run()
