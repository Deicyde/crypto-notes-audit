"""Exact support counts and conditional moments at n=8, then integer bounds."""
from fractions import Fraction as R
from itertools import combinations
from math import comb, factorial
from random import Random

n,k,m = 8,3,64
edges = [sum(1<<i for i in s) for s in combinations(range(n),k)]
assert len(edges)==56 and comb(n-1,k-1)<=2**k*k
# At q=1 the possible supports form a packing of pairs.
counts = [0]*(len(edges)+1)
witness = {}
def collect(X, A):
    counts[len(X)]+=1
    witness.setdefault(len(X), X)
    while A:
        a,*A = A
        collect(X+(a,),[b for b in A if (a&b).bit_count()<2])
collect((),edges[:])
assert len(witness)==9
print('q1 support packings by size',counts[:9])

# Onto maps from m labeled slots to a fixed set of r labeled supports.
onto=[1]+[0]*len(edges)
for _ in range(m):
    onto=[0]+[j*(onto[j]+onto[j-1]) for j in range(1,len(onto))]
for q in (1,2):
    families=counts if q==1 else [comb(len(edges),r) for r in range(len(onto))]
    for orders in (1,factorial(k)):
        weights=[f*a*(orders*2**k)**r for r,(f,a) in enumerate(zip(families,onto))]
        total=sum(weights)
        mean=R(sum(r*w for r,w in enumerate(weights)),total)
        ez=sum(w*2**n*R(7,8)**r for r,w in enumerate(weights))/total
        assert (ez>1)==(q==1)
        print('q',q,'orders',orders,'mean rows %.6f, mean solutions %.6f'%(mean,ez))

# The second moment ratio is bounded using the largest degree D.
p=R(1,8)
for r,X in witness.items():
    D=3
    assert max(sum((e>>i)&1 for e in X) for i in range(n))<=D
    f0,f1=(1-2*p)/(1-p)**2,1/(1-p)
    ratio=R(0)
    for u in range(1<<n):
        a=sum((e & u)==e for e in X)
        ratio+=f1**a*f0**(r-a)/2**n
    moment=p*f1**D+(1-p)*f0**D
    assert 1<=ratio and ratio**D<=moment**r
    assert moment<=1+comb(D,2)*p**3/(1-p)**(D+1)
    if r==8:
        assert sum(comb(sum((e>>i)&1 for e in X),2) for i in range(n))<comb(r,2)
        print('q1 largest witness, exact second moment ratio',ratio)

# Each support forbids one assignment to its three variables.
# A concrete q=2 unsatisfiable tuple reaches m by repeating one clause.
for seed in range(1000):
    gen = Random(seed)
    clauses=[(e,e & gen.randrange(1<<n)) for e in edges]
    clauses += [clauses[0]]*(m-len(clauses))
    if all(any(v&e==bad for e,bad in clauses) for v in range(1<<n)):
        break
else:
    raise AssertionError
assert all((e&f).bit_count()<=2 for (e,_),(f,_) in combinations(set(clauses),2))
print('q2 unsatisfiable witness, all assignments tested',2**n,'seed',seed)

# Test the claimed slack and probability comparison, using powers of two
# only. ln 2 < 1, so exp(-x) <= 2^(-x) for positive x.
for k in [48,64,96,128,256,512]:
    for n in [2**k,2**(k+1)-1]:
        m=n*n
        N=n*2**k
        D=2**k*k
        u=(k-1)*N//k
        d=R(m*comb(k,3)**2,comb(n,3))
        assert 2*k*d <= 1
        assert R(u*k,n)/(1-d) <= (1-R(1,2*k))*D
        assert R(D,8*k*k)>k+2
        # log2 T >= k^2, T is the number of ordered signed clauses.
        assert 2**k*(n-k+1)**k>=2**(k*k)
        # ratio for at most 4N/5 distinct rows, with 1-d >= 1/2.
        exponent=1+u+m+2*(k+1)*m-(u-(4*N//5))*k*k
        assert exponent < -N
print('conditional tail and degree slack checked at 12 endpoint sizes')
