"""Finite verification of the graph restriction, censoring and winner counts."""
from itertools import combinations, product
from math import comb
from fractions import Fraction as F

assert __debug__
pairs=0
for p in range(2,6):
    for n in range(p,10):
        vertices=range(n)
        edges=list(combinations(vertices,p))
        for s in range(p,n+1):
            S=set(range(s))
            hits={e for e in edges if S.issuperset(e)}
            fixed=set(range(p-2))
            graph={e:frozenset(e)-fixed for e in edges if fixed.issubset(e)}
            assert len(set(graph.values()))==len(graph)==comb(n-p+2,2)
            assert all((e in hits)==(pair<=S) for e,pair in graph.items())
            for other in combinations(vertices,s):
                R=set(other)
                d=len(S-R)
                cuts={e for e in edges if R.issuperset(e)}
                count=len(hits-cuts)
                assert len(cuts-hits)==count==comb(s,p)-comb(s-d,p)
                assert p*count>=d*comb(s-1,p-1)
                pairs+=1
print('graph restrictions and equal-size competitors through nine vertices',pairs)

def power_column(matrix):
    m=len(matrix)
    cols=[[int(i==j) for i in range(m)] for j in range(m)]
    for _ in range(3):
        cols=[[sum(x*y for x,y in zip(a,c)) for a in matrix] for c in cols]
    return max(cols, key=lambda c:sum(z*z for z in c),default=[])

# A fixed true seed. Recompute from scratch after toggling the edges used
# for the held-out score. Never inspect one of these bits in the estimator.
def estimator(bits,v):
    rest=[u for u in range(1,5) if u!=v and bits[0,u]>0]
    mat=[[0 if u==w else bits[min(u,w),max(u,w)] for w in rest] for u in rest]
    return rest,power_column(mat)
edges=list(combinations(range(5),2))
cases=0
for tape in product([-1,1],repeat=len(edges)):
    bits=dict(zip(edges,tape))
    for v in range(1,5):
        original=estimator(bits,v)
        other={e:(-z if v in e else z) for e,z in bits.items()}
        assert original==estimator(other,v)
        rest,w=original
        for inside in (False,True):
            mean=F(0)
            for values in product([-1,1],repeat=len(rest)):
                weight=F(1)
                for u,z in zip(rest,values):
                    weight*=F(2+z,4) if inside and u<=3 else F(1,2)
                mean+=weight*sum(x*y for x,y in zip(w,values))
            assert mean==(F(sum(x for u,x in zip(rest,w) if u<=3),2) if inside else 0)
            cases+=1
print('held-out estimators and exact conditional means on five vertices',cases)

# For each fixed rational bias check threshold and sign tails exactly.
from math import exp
for t in range(1,65):
    for j in (1,2,3):
        bias=F(j,4)
        def mass(k,p):
            return comb(t,k)*p**k*(1-p)**(t-k)
        win={k for k in range(t+1) if 2*k-t >= bias*t/2}
        false_hit=sum(mass(k,F(1,2)) for k in win)
        miss=1-sum(mass(k,(1+bias)/2) for k in win)
        assert max(false_hit,miss)<=exp(-float(t*bias**2/8))
print('binomial probability checks at three rational biases and 64 seed sizes',192)
