"""Finite checks of the two-axis bound and the character-counting step."""
from fractions import Fraction as Q
from itertools import combinations, product

# Every binary error set on 3x4 with one observation or 2x3 with two.
# Use small cutoffs only for checking the counting identities.
total = 0
for m,n,w in ((3,4,1), (2,3,2)):
    cells = list(product(range(m),range(n),range(w)))
    for bits in product(range(2),repeat=len(cells)):
        errors = [c for c,b in zip(cells,bits) if b]
        rows = [sum(i==x for x,y,_ in errors) for i in range(m)]
        cols = [sum(j==y for x,y,_ in errors) for j in range(n)]
        for k,l in ((2,3),(3,2),(16,256)):
            h = [k*r>n*w for r in rows]
            g = [l*c>m*w for c in cols]
            low = sum((not h[x])+(not g[y]) for x,y,_ in errors)
            area = sum(h)*sum(g)*w
            assert len(errors) <= low+area
            assert area*m*n*w <= k*l*len(errors)**2
            total += 1
print(total,"row and column decompositions including repeated cells")

# All multilinear quadratic functions in three binary coordinates.
# A fixed pair of distinct symbols must disagree on half even with signs.
symbols = list(product(range(2),repeat=3))
basis = [[1,*u,*(a*b for a,b in combinations(u,2))] for u in symbols]
words = [[sum(x*y for x,y in zip(b,p))%2 for b in basis]
         for p in product(range(2),repeat=7)]
cases = 0
for x,y in combinations(range(8),2):
    for a,b in product(range(2),repeat=2):
        assert 2*sum((w[x]^a)!=(w[y]^b) for w in words)==len(words)
        cases += 1
print(cases,"signed pairs of evaluations over all 128 functions")

# Use actual coefficients throughout the final numerical checks.
detection = min(Q(7,8),Q(7,8)-10*(Q(1,256)+Q(1,2**20)))
assert detection*(1-4096*Q(1,2**17)) > Q(4,5)
k = 5610
g = Q(1,2**63)
h = k*(k//2+1)+2
for baseline, factor in [(h,1+Q(1,2**89)),
                         (2*k*k+h,(1+Q(1,2**93))*(1+Q(1,2**99))**2)]:
    assert factor*(baseline+g/8)-baseline < g/2
for j in [91,92,128,256,512]:
    q = 4**j
    assert Q(19,2*q)+10240*g < Q(1,2**49)
    assert Q(2*(2**j)+13,q) < Q(1,2**89)
print("Both threshold margins and all five field-size checks passed")
