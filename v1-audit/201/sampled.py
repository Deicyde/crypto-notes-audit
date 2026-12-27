"""Test the empirical-histogram reading at delta=1/4 and rate 1/8."""
from math import comb
from fractions import Fraction as Q
from itertools import combinations
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for k in range(2,11):
    n = 8*k
    m = 1 << k
    marker = ((1 << (2*k+1))-1) << k
    words = [i | z for i in range(m) if i.bit_count()%2==0 for z in (0,marker)]
    assert len(set(words))==m and all(0<=x<(1<<n) for x in words)
    d = [0]*(n+1)
    for a,b in combinations(words,2):
        d[(a^b).bit_count()] += 2
    d[0] = m
    # For either block the number of even-weight flips gives the histogram.
    assert sum(d)==m*m and d[n]==0
    for j in range(0,k+1,2):
        assert d[j]==d[2*k+1+j]==m*comb(k,j)
    assert sum(d[2*k:])==m*m//2 and not any(d[2*k::2])
    # The last transform coefficient before and after removing short distances.
    assert sum((-1)**i*x for i,x in enumerate(d))==0
    last = 1+sum((-1)**j*Q(d[j],m) for j in range(2*k,n+1))
    assert last==1-m//2 and last<0
    loss = 1-Q(2,m)
    assert 1-(1-loss)*m//2==0
    # Uniform m-subsets of the cube. Counting antipodal pairs by linearity.
    expectation = Q(m*(m-1),2*((1<<n)-1))
    assert expectation < Q(1,2**(6*k+1))
    print(f"k={k}: length={n}, codewords={m}, last unnormalized dual sum={last}, minimum loss from parity={loss}")
# At k=2 also count all 4-subset samples free of antipodal pairs in two ways.
v = 2**16
no_pairs = 16*comb(v//2,4)
assert no_pairs==comb(v,4)-(v//2)*comb(v-2,2)+comb(v//2,2)
print("Length 16, probability of a sample with zero antipodal pairs =",Q(no_pairs,comb(v,4)))
