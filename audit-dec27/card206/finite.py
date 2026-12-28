"""Independent integer checks of the affine covers for small prime orders."""
from itertools import combinations, product
from math import comb, prod

def check(Q, q, b):
    assert Q in (2,3,5) and b > 0
    # Each point receives b different evaluation positions.
    points = list(product(range(Q), repeat=q))
    s = Q**q*b
    m = Q**(q-1)*b
    k = m+1
    normals = (v for v in points if any(v))
    blocks = {}
    for v in normals:
        for u in range(Q):
            B = frozenset(i for j,p in enumerate(points) for i in range(j*b,(j+1)*b)
                          if sum(a*x for a,x in zip(v,p)) % Q == u)
            assert len(B) == m
            blocks[B] = blocks.get(B,0)+1
    assert set(blocks.values()) == {Q-1}
    count = len(blocks)
    assert count == Q * sum(Q**i for i in range(q))
    # Across all r-subsets, independently recompute the incidence lower bound.
    lower = 1
    for r in range(q,-1,-1):
        if r != q:
            lower = ((s-r)*lower + m-r-1)//(m-r)
        least = min(sum(B.issuperset(T) for B in blocks)
                    for T in combinations(range(s),r))
        assert least >= lower
    assert count == lower
    # Check actual integer polynomials on twice as many distinct points.
    # Normalize by the nonzero constant only after checking all zeros.
    for B in blocks:
        poly = [1]
        for j in sorted(B):
            a = j+1
            poly = [x-a*y for x,y in zip([0]+poly,poly+[0])]
        assert len(poly)==k and poly[0] == prod(-j-1 for j in B) != 0
        def evaluate(a):
            z = 0
            for c in reversed(poly):
                z = z*a+c
            return z
        assert {i for i in range(2*s) if evaluate(i+1)==0} == B
    print('Q',Q,'q',q,'b',b,'k',k,'n',2*s,'q-subsets',comb(s,q),
          'blocks',count,'aleph index',count-1,'size hypothesis',q>=2 and k>=8*q)

for parameters in [(2,1,3),(2,2,8),(2,3,4),(2,3,6),(2,4,4),(3,2,5),(3,3,1),(5,2,1)]:
    check(*parameters)
