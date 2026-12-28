"""Independent minor extension and exact constant-symbol check on a small field."""
from fractions import Fraction as Q
from itertools import product, permutations
from collections import Counter

# Four elements in the polynomial basis 1,t with t²=t+1.
K = range(4)
def times(a,b):
    v=(a if b&1 else 0) ^ (a<<1 if b&2 else 0)
    return v^7 if v&4 else v
T = [[times(a,b) for b in K] for a in K]
points = list(product(K, repeat=3))
def minors(x,y,z):
    return (1,x,y,T[x][y]^T[z][z])
vectors = [minors(*p) for p in points]
def evaluate(coeff):
    return tuple(T[a][t]^T[b][x]^T[c][y]^T[d][w] for t,x,y,w in vectors
                 for a,b,c,d in [coeff])
def extend(table):
    # Interpolate at 00,10,01,11 before replacing XY by the determinant.
    a,b,c,d = table
    value = evaluate((a,b^a,c^a,d^a^b^c))
    for i,t in enumerate(table):
        assert value[points.index((i&1,i>>1,0))] == t
    return value

stats = Counter()
for table in product(K,repeat=4):
    freq = Counter(extend(table))
    assert len(freq)==1 or list(sorted(freq.values()))==[16]*4
    stats['constant' if len(freq)==1 else 'uniform'] += 1
print('single-block distributions:', dict(stats))

# The input, two constant names, and one padding name.
# Evaluate all 24 namings directly.
L = [extend(tuple(int(i==j) for j in K)) for i in K]
def count(name,r):
    i,b,c,_ = name
    falsity = (T[r][r]^r,r,r^1,r^1)
    triples = ((i,i,i),(b,b,b),(c,c,c),(i,b,c))
    # For the first two matrices collect identical linear combinations
    # of third-block indicator polynomials, then sum their nonzero counts.
    pairs = Counter()
    for x,y in product(range(len(points)),repeat=2):
        coef = [0]*4
        for (a,d,e),v in zip(triples,falsity):
            coef[e] ^= T[T[L[a][x]][L[d][y]]][v]
        pairs[tuple(coef)] += 1
    return sum(n*sum(x!=0 for x in extend(c)) for c,n in pairs.items())
all_counts=Counter()
for name in permutations(K):
    values=[count(name,r) for r in K]
    assert min(values)==values[1]==48**3
    all_counts.update([tuple(values)])
print('nonzero triple counts for r=0,1,t,1+t across all namings:',dict(all_counts))
print('number of triples per test:',64**3)

# For the theorem bounds evaluate exact rational arithmetic at j=23.
q=4**23
d=Q(1,2**49)
p=Q(1,2**17)
eta=Q(1,2**20)
fac=Q(7,8)-10*(p+d+eta)
assert 13*fac>11
agree=Q(18,q)**3+3*14*d
assert agree < Q(1,2**43)
assert 1-Q(3,q) < (1-Q(1,q))**3
print('j=23: lower bound on mixing factor',fac)
print('j=23: upper bound on near-perfect agreement',agree,'< 2^-43')
print('j=23: minimum constant rejection',(1-Q(1,q))**3/8)
