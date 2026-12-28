"""Independent small-field coefficient and counting diagnostics.
The field here tests identities. It is outside the theorem's size range.
"""
from itertools import permutations, product
from fractions import Fraction as Q
from random import Random

def gf(x, y):
    r = (x if y & 1 else 0) ^ ((x << 1) if y & 2 else 0)
    return r ^ 7 if r & 4 else r

table = [[gf(x,y) for y in range(4)] for x in range(4)]
def m(x, y, *zs):
    t = table[x][y]
    for z in zs:
        t = table[t][z]
    return t

def basis(u, v, w):
    # Symmetric 2 by 2 block [[u,w],[w,v]]. In characteristic two
    # each corner indicator is a sum of principal minors on supersets.
    det = m(u,v) ^ m(w,w)
    return (1 ^ u ^ v ^ det, u ^ det, v ^ det, det)

points = [basis(*a) for a in product(range(4), repeat=3)]
corners = [basis(i&1, i>>1, 0) for i in range(4)]
assert all(v[j] == (i == j) for i,v in enumerate(corners) for j in range(4))
assert len(set(points)) == 64
rng = Random(184)
checks = 0
cases = set()
for i,b,c,r in permutations(range(4)):
    for gate in (False, True):
        # r is either unused or the output of NAND(i,i).
        o = r if gate else i
        for p in set(range(4)) - {o}:
            for _ in range(12):
                x,y,z = (rng.choice(points) for _ in range(3))
                def w(u,v,s):
                    return m(x[u], y[v], z[s])
                def diag(u):
                    return w(u,u,u)
                a = diag(b)^diag(c)^diag(r)
                lam = w(o,b,c)
                for u,v,h in product(range(4), repeat=3):
                    nand = m(w(i,i,r), m(u,v)^h^1) if gate else 0
                    paper = m(w(o,p,o), h^1) ^ nand
                    for d in range(4):
                        paper ^= m(diag(d), m(u,v)^h)
                    lean = (m(diag(i), m(u,v)^h) ^ m(diag(b),h) ^ m(diag(c),h^1)
                            ^ m(w(o,b,c),u^1) ^ nand)
                    f = m(diag(r),h)^diag(c)^lam^m(w(o,p,o),h^1)
                    assert paper ^ lean == m(a,u,v)^m(lam,u)^f
                    cases.add((gate,p==c, bool(m(z[o],h^1))))
                    checks += 1
assert len(cases) == 8
print('GF(4), 64 symmetric blocks, 24 namings, input or NAND output, all auxiliary choices')
print('comparisons with separately evaluated equations', checks)
# Exhaust all 3 by 3 success patterns at q=8,12,16. Tag every pair
# exceeding the allowed joint count. This is the sparsest valid relation.
tested = 0
for row in product(range(8), repeat=3):
    s = sum(i.bit_count() for i in row)
    for q in (8,12,16):
        if all(q*sum(q*(i&j).bit_count()>12 for j in row) <= 12 for i in row):
            assert q*s*s <= 4*3**4+4*s*3**2
            tested += 1
print('admissible 3 by 3 incidence cases',tested)
l = 2**23
delta = Q(2*l+13, l*l)
assert delta < Q(2**20+1,2**42)
assert (1-delta)/8- Q(1,2**52) > Q(12499997,100000000)
print('at j=23, agreement upper bound',delta)
print('sum of rejection probabilities at least',(1-delta)/8)
