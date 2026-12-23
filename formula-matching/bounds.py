"""Exact comparisons for a local sensitivity inequality. Python 3.11+, no packages."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb

if not __debug__:
    raise SystemExit('Assertions must be enabled')

# Every transcendental comparison below uses a rational enclosure. For 1 <= x <= 2,
# log x = 2 sum z^(2j+1)/(2j+1), z = (x-1)/(x+1), 0 <= z <= 1/3.
@lru_cache(None)
def unit_log(x):
    assert 1 <= x <= 2
    z = Q(x-1,x+1)
    p = z
    lo = 0
    for j in range(28):
        lo += 2*p/(2*j+1)
        p *= z*z
    return lo, lo+2*p/(57*(1-z*z))

@lru_cache(None)
def log(x):
    x = Q(x)
    assert x > 0
    if x < 1:
        a,b = log(1/x)
        return -b,-a
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    u,v = unit_log(x)
    l,h = unit_log(Q(2))
    return u+k*l,v+k*h

def compare(terms):
    """Sign of log(product(x**p for x,p in terms)). Indeterminate raises."""
    lo = hi = 0
    for x,p in terms:
        l,h = log(x)
        lo += min(l*p,h*p)
        hi += max(l*p,h*p)
    assert lo > 0 or hi < 0
    return 1 if lo > 0 else -1

def endpoint(ds,ts,root_floor,sign,denom=None):
    d,theta = Q(ds),Q(ts)
    q = 2+d
    l = Q(root_floor)
    h = l+Q(1,10**11)
    def deriv(t):
        return compare([(1+t,1+d),((2-d*t)/4,1)])
    assert 0 < l < h < 1 and deriv(l)<0<deriv(h)
    # At the unique maximum, C = 2q / [t(2-dt)], decreasing in t.
    # To certify C<K use the upper bound at l. Reverse for C>K.
    t = l if sign>0 else h
    c = 2*q/(t*(2-d*t))
    assert compare([(2*(1+d)/c,1),(d,-d/(1+d)),(theta,q/(1+d))])==sign
    if denom is not None:
        assert compare([(denom*(1-theta),1),(2,-q)])==1
    print('delta='+ds, 'theta='+ts, 'root lower endpoint '+root_floor+' (width 1e-11)',
          'K > C' if sign>0 else 'K < C', *([] if denom is None else ['denominator '+str(denom)]))

endpoint('0.5','0.9835','0.86896648655',1,343)
endpoint('0.53','0.9973','0.86482490274',1,2140)
endpoint('0.53579','0.999999','0.86407809849',1,5800000)
endpoint('0.535791','1','0.86407797100',1)
endpoint('0.53579272','1','0.86407775173',1)
endpoint('0.53579273','1','0.86407775045',-1)

# A genuine 105-bit pair, with a shared AND and two disjoint 19-of-51 gates.
q = Q('2.5358')
s = 10**12
@lru_cache(None)
def enclose(a):
    if a == 0:
        return 0,0
    # Bisection on the integer scaled power using log comparisons.
    # Include powers with exact rational value without relying on equality of logs.
    if a == 1:
        return s,s
    l,h = s,a**3*s
    while l+1<h:
        m = (l+h)//2
        if compare([(a,q),(Q(m,s),-1)])>0:
            l=m
        else:
            h=m
    return l,h

def values(c,i,j):
    f,g = (int(c==3 and a>=19) for a in (i,j))
    return f,g,f*g

def sens(c,i,j):
    start = values(c,i,j)
    total = [0]*3
    for count,other in [(c,(c-1,i,j)),(3-c,(c+1,i,j)),(i,(c,i-1,j)),
                        (51-i,(c,i+1,j)),(j,(c,i,j-1)),(51-j,(c,i,j+1))]:
        if count:
            for r,v in enumerate(values(*other)):
                total[r] += count * (v!=start[r])
    return tuple(total)

assert sens(3,19,19)==(22,22,41)
assert sens(3,18,19)==(33,22,33)
assert sens(3,19,18)==(22,33,33)
assert sens(3,18,18)==(33,33,0)
assert sens(2,19,19)==(1,1,1)
def linear(coeff):
    lo = hi = 0
    for a,m in coeff.items():
        x,y=enclose(a)
        lo += min(m*x,m*y)
        hi += max(m*x,m*y)
    return lo/s,hi/s

# Deficit of a top minus the precise shares of its 19^2 faces.
# Side contribution per face 2*22^(q-1)/33, bottom 2*33^(q-2).
gap = linear({41:Q(1),22:-2-Q(2*19**2,22*33),33:-Q(2*19**2,33**2)})
assert Q('0.03991570')<gap[0]<gap[1]<Q('0.03991572')
print('105 bits, q=2.5358, 361 faces per tight top, deficit remaining in (0.03991570, 0.03991572)')
counts = Counter()
total = 0
for c in range(4):
    for i in range(52):
        for j in range(52):
            a,b,h=sens(c,i,j)
            assert (h>max(a,b))==((c,i,j)==(3,19,19))
            mult=comb(3,c)*comb(51,i)*comb(51,j)
            total += mult
            counts[a] += mult
            counts[b] += mult
            counts[h] -= mult
assert total==2**105
lo,hi=linear({i:Q(n,total) for i,n in counts.items()})
assert lo>0 and hi-lo<Q(1,10**10)
print('Checked 10,816 symmetry classes covering exactly', total, 'inputs.')
print('Global mean slack times 10^8 is strictly between',lo*10**8//1,'and',hi*10**8//1+1)
