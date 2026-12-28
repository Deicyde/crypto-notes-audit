"""Rational certificates for the large instance and a finite check of the alternative proof."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

r, d, n = 3, 2**300, 27 * 2**3000
t = (2**(6*r+49) * r**6)**(5*r) * d**5
rho = F(1, 64*r*4**r)
# 2/3 < log 2 < 3/4, by the series 2 atanh(1/3).
assert 2**15 < 4/rho < 2**16 and F(2, 3)*15 > 8 and F(3, 4)*16 == 12
lo, m = 2**105, 2**107
assert lo**r < 2*d*8/rho < 2*d*12/rho < m**r
Pmax = 256*r*(5*r)*12*m/rho**3
Pmin = 256*r*(5*r)*8*lo/rho**3
assert Pmin > 1 and (4*Pmax+4)**(5*r) <= t < 2**2655
blocks, s = 64, n // 4608
assert s % 3 == 0 and s == F(8,3)*rho*n and blocks*s*72 == n
assert m < d-1 < s and n-blocks*s >= t and t < rho*n/9
# Top-level arrivals and tagged suffixes. The left branch wins for all three moves.
assert F(6,lo**2) + F(s,3*n) + F(t,n) < rho
tags = n - blocks*s
for i, tag_drop in enumerate([4,2,2]):
    newly, earlier = blocks*(s//3), blocks*i*(s//3)
    pending = blocks*s-earlier-newly
    assert tag_drop*tags+4*newly > 4*pending + 2*earlier
print('r=3, 2^105 < q < 2^107, length M has', t.bit_length(), 'bits')
print('rank d, full support, block fraction', F(blocks*s,n), 'three strict left choices')

# Every set of at least 9 rho n/8 in a block already exceeds the split limit.
cut = F(9,8)*rho
assert (cut-F(m,n))/(1+F(s,n)) > rho
excess = blocks*(F(s,n)-2*cut)
assert excess > 16*rho
print('exceptions needed strictly above',excess/rho,'rho n, allowed 16 rho n')

# The lost partition mass from truncation is at most half, even after a link.
Hmax = F(m*m,n)
assert Hmax < F(1,3) and s*Hmax/(d-m) < F(1,2)
assert 2*blocks == 2**7 and 7+m*Hmax < 8
charge = rho**4*lo/(256*12)
assert charge > 2**37
# One entire block qualifies for the sharing lemma even at the reduced scale.
assert s >= rho**2*n/4 and (1-F(m,s))/(1+F(s,n)) > F(1,2)
assert 1+F(s*lo**2,n) >= 4 and blocks//2-(blocks-1)*F(1,4) > 16
assert (1+s*Hmax)*F(m,n) < 1
assert F(s,n) <= 16*rho
print('every unchanged-weight loss < 8, required charge > 2^37')
print('singleton and reduced weights suffice, remaining supported data fit in exceptions')

# Check a one-step decrease of the minimized cost for ALL nested nonempty
# downsets J subset K of a three-element set. A face is an integer mask.
def subsets(a):
    return tuple(x for x in range(a+1) if (x & a) == x)


def ideals():
    for bits in product([False,True], repeat=7):
        A = frozenset([0]+[i for i,v in enumerate(bits,1) if v])
        if all(set(subsets(x)) <= A for x in A):
            yield A


@lru_cache(None)
def exp_bounds(x):
    # |x| <= 7. Taylor's tail is at most a geometric series from term 65.
    if x == 0:
        return F(1),F(1)
    if x < 0:
        l,u = exp_bounds(-x)
        return 1/u,1/l
    assert x <= 7
    term = lower = F(1)
    for i in range(1,65):
        term *= x/i
        lower += term
    return lower, lower+term*x/65/(1-x/66)


def ge(ratio, x):
    # Decide log(ratio) >= x with certified rational endpoints.
    l,u = exp_bounds(x)
    assert ratio < l or ratio >= u
    return ratio >= u


def Z(K,B,h):
    return sum(h**x.bit_count() for x in K if x & B == x)


def minimum(K,H):
    z,p,B = F(1),3*H/4,0
    for A in range(1,8):
        v,u = Z(K,A,H),(3-A.bit_count())*H/4
        if ge(z/v,u-p):
            z,p,B = v,u,A
    return z,p,B


I = list(ideals())
assert len(I)==19
count = partial = 0
for H in map(F,(4,6,8,12)):
    b = F(1,64)
    cost = {K:minimum(K,H) for K in I}
    for K,(z,p,B) in cost.items():
        for J in I:
            if not J<=K:
                continue
            for D in subsets(B):
                c = b*D.bit_count()/4
                if not D or not ge(Z(J,D,b),2*c):
                    continue
                for T in J:
                    link = frozenset(x for x in K if not x&T and (x|T) in K)
                    v,u,_ = cost[link]
                    if ge(z/v,c+u-p):
                        break
                else:
                    raise AssertionError((K,J,H,D))
                assert T
                count += 1
                partial += B!=7
assert partial > 0
print('three labels,',len(I),'complexes,',count,'qualified cases,',partial,'with nonempty exclusions')
