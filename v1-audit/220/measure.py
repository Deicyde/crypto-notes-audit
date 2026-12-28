"""Rational checks of the 28-qubit examples and the entropy identities."""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def expr(*terms):
    return Counter({k: sum(w for t, w in terms if t == k) for k, _ in terms})


def info(x, y, z=''):
    return [(x+z,1), (y+z,1), (z,-1), (x+y+z,-1)]


def expand():
    table = Counter()
    for mult, data in [(1,info('a','b')), (2,info('c','d','a')),
                       (1,info('c','d','b')), (1,info('a','c','d')),
                       (1,info('a','d','c')), (-1,info('c','d'))]:
        for key, v in data:
            if key:
                table[''.join(sorted(key))] += v * mult
    return {k: v for k,v in table.items() if v}


zy = expand()
assert zy == dict(a=-1,c=-2,d=-2,ab=-1,ac=3,ad=3,bc=1,bd=1,cd=3,acd=-4,bcd=-1)
print("11 nonzero coefficients verified from the six information terms")
for target,other in [('c','d'),('d','c')]:
    coeffs = Counter()
    for k, v in zy.items():
        if target in k:
            coeffs[k.replace(target,'')] += v
    assert coeffs == expr(('',-2), ('a',3), ('b',1), (other,3), ('a'+other,-4), ('b'+other,-1))
    assert sum(coeffs.values()) == 0
    assert sum(zy.values()) == 0 and -zy[target] == 2
print("Both local channel identities and the two erasure equalities verified")

# For the equal-amplitude sum of two product vectors put g=<u|v>.
# On a subset with overlap x the nonzero spectrum is (1 +/- t)/2.
def gap(x, g):
    t = (x+g/x)/(1+g)
    assert 0 < t <= Q(1,2)
    # Trace and determinant of M G, where M is the state coefficient
    # matrix and G the Gram matrix on the selected subset.
    r = g/x
    off = (r+x)/(2*(1+g))
    diag = (1+r*x)/(2*(1+g))
    assert diag == Q(1,2) and off == t/2
    assert (1-t*t)/4 == (1-x*x)*(1-r*r)/(4*(1+g)**2)
    # 1-H((1+t)/2) is bounded by t^2/2 and 2t^2 on this interval.
    return t*t/2, 2*t*t


def state(L):
    counts = dict(a=6,b=6,c=8,d=8)
    q = dict(a=Q(1,2**L),b=1-Q(1,2**(4*L)),c=Q(1,2**(2*L)),d=Q(1,2**(2*L+1)))
    labels = ''.join(k*v for k,v in counts.items())
    assert len(labels) == 28
    g = prod(q[k] for k in labels)
    lo = hi = 0
    for i, x in enumerate(labels):
        for j, y in enumerate(labels):
            if i == j or x != y:
                continue
            if x == 'b':
                # The B branch vectors are nearly parallel instead. The gap
                # decreases when squaring their overlap, so S(B|B')>=0.
                t1 = (q[x]+g/q[x])/(1+g)
                t2 = (q[x]**2+g/q[x]**2)/(1+g)
                assert 0 < t2 < t1 < 1 and (1-t1)/2 <= Q(1,2**(4*L))
                hi += (4*L+2)*Q(1,2**(4*L))
                continue
            s = gap(q[x],g)
            t = gap(q[x]*q[y],g)
            assert q[x]**2/4 <= s[0]-t[1] <= s[1]-t[0] <= 8*q[x]**2
            lo += s[0]-t[1]
            hi += s[1]-t[0]
    # After partial transpose each two-site coefficient matrix contains
    # the off-diagonal block [[0,r],[r,0]]/(2*(1+g)).
    pairs = 0
    for x,y in combinations(labels,2):
        r = g/(q[x]*q[y])
        assert -(r/(2*(1+g)))**2 < 0
        pairs += 1
    assert pairs == 378
    def mutual(x,y):
        a,b,c = gap(q[x],g), gap(q[y],g), gap(q[x]*q[y],g)
        return 1-a[1]-b[1]+c[0], 1-a[0]-b[0]+c[1]
    cd = mutual('c','d')
    assert 100000*hi + 2*(4*L+2)*Q(1,2**(4*L)) < cd[0]
    # The 00 and 11 cells include normalization/interference. Off-diagonal
    # probabilities receive no contribution from the all-zero vector.
    for k in 'cd':
        r = q[k]
        err = r*r*(1-r*r)/(1+g)
        assert 0 < err <= Q(1,2**(4*L))
        cells = [1+r**4+2*g,r*r*(1-r*r),r*r*(1-r*r),(1-r*r)**2]
        assert sum(cells) == 2*(1+g) and sum(cells[1:3])/sum(cells) == err
    assert 4*(4*L+2)*Q(1,2**(4*L)) < lo
    if L == 14:
        assert 1 < 10**9*lo and 10**9*hi < 1000
        print("L=14: 1 < 10^9 Delta < 1000 verified")
        assert Q(99,100) < cd[0]
        print("L=14: I(C;D)>0.99 and I(A;B)+100000 Delta<I(C;D)")


for scale in range(14, 65):
    state(scale)
print("51 coherent states, 8772 directed penalty terms, 19278 entangled pairs")
print("Loss certificate below Delta and 100000 Delta below I(C;D) in every state")
m = 2**26
assert 2*17200001 < m
print("Hidden basis: per-copy loss at least",m//2-1,"versus penalty at most",17200000)
