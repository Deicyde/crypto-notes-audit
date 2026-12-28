"""Binary twisted cubes in dimension three, with exact real cyclotomic arithmetic."""
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

N = 8
V = range(N)
triples = list(combinations_with_replacement(range(3), 3))
forms = range(1 << len(triples))
scale = 2 * N**4
# Twice the real part of each eighth root of unity, as u + v sqrt(2).
real = [(2,0),(0,1),(0,0),(0,-1),(-2,0),(0,-1),(0,0),(0,1)]

def nonnegative(u, v):
    if u >= 0:
        return v >= 0 or u*u >= 2*v*v
    return v > 0 and 2*v*v >= u*u

def dot(a,b):
    return (a & b).bit_count() % 2

# The affine action preserves the inequalities and carries pairs of
# correcting linear forms to pairs of correcting linear forms.
def affine_maps():
    for u,v,w,t in product(V, repeat=4):
        if u and v not in (0,u) and w not in (0,u,v,u^v):
            yield tuple(t ^ (u if x&1 else 0) ^ (v if x&2 else 0) ^
                        (w if x&4 else 0) for x in V)

maps = list(affine_maps())
assert len(set(maps)) == 1344
left = set(range(1 << N))
supports = []
while left:
    m = min(left)
    A = tuple(x for x in V if (m >> x) & 1)
    orbit = {sum(1 << pi[x] for x in A) for pi in maps}
    assert orbit <= left
    left -= orbit
    supports.append(m)
assert len(supports) == 10

def coefficient_mask(a,b,c):
    m = 0
    for j,t in enumerate(triples):
        for i,k,l in set(permutations(t)):
            m ^= ((a>>i) & (b>>k) & (c>>l) & 1) << j
    return m

defect_bits = [coefficient_mask(1<<i,1<<i,1<<j) ^
               coefficient_mask(1<<i,1<<j,1<<j) for i,j in [(0,1),(0,2),(1,2)]]
def defect(t):
    return sum(dot(t,x) << j for j,x in enumerate(defect_bits))

def repair_mask(l,m):
    def value(i,j,k):
        return ((l>>i) & (l>>j) & (m>>k) & 1) ^ ((l>>j) & (l>>k) & (m>>i) & 1) ^ ((l>>k) & (l>>i) & (m>>j) & 1)
    return sum(value(*t) << j for j,t in enumerate(triples))

repairs = [[] for _ in V]
for l,m in permutations(range(1,N),2):
    r = repair_mask(l,m)
    assert defect(r) != 0
    repairs[defect(r)].append(r)
assert all(len(set(s)) == 6 for s in repairs[1:])
balanced = [t for t in forms if not defect(t)]
assert len(balanced) == 128
cases = [(t,[t^r for r in repairs[defect(t)]]) for t in forms if defect(t)]
assert all(not defect(dest) for _,dests in cases for dest in dests)

# Track the eight actual vertices, including repeats and signs.
cubes = []
for a,b,c in product(V,repeat=3):
    h = coefficient_mask(a,b,c)
    for x in V:
        pos = (x^a^b^c, x^a, x^b, x^c)
        neg = (x^a^b,x^b^c,x^c^a,x)
        mask = sum(1<<j for j in set(pos+neg))
        cubes.append((h,mask,*pos,*neg))

def walsh(A):
    w = 1
    while w < len(A):
        for k in range(0,len(A),2*w):
            for i in range(k,k+w):
                A[i],A[i+w] = A[i]+A[i+w],A[i]-A[i+w]
        w *= 2

def scores(m,phase):
    u,v = [0]*len(forms),[0]*len(forms)
    for h,mask,a,b,c,d,e,f,g,x in cubes:
        if m & mask == mask:
            k = phase[a]+phase[b]+phase[c]+phase[d]-phase[e]-phase[f]-phase[g]-phase[x]
            r,s = real[k%8]
            u[h] += r
            v[h] += s
    walsh(u)
    walsh(v)
    return list(zip(u,v))

# Check all seven generators for the phase translations used to omit
# equivalent tables. A coefficient on three indices depends only on their set.
for S in range(1,N):
    P = [(1 << (S.bit_count()-1)) * int((x&S)==S) for x in V]
    T = sum(1<<j for j,t in enumerate(triples) if sum(1<<i for i in set(t)) == S)
    assert not defect(T)
    for h,_,a,b,c,d,e,f,g,x in cubes:
        assert (P[a]+P[b]+P[c]+P[d]-P[e]-P[f]-P[g]-P[x]) % 8 == 4*dot(h,T)

@lru_cache(None)
def check(u,v,a,b):
    # The factor 2 is 2^(rank K/2) and the factor 4 is the frequency count.
    assert nonnegative(scale-2*u,-2*v)
    assert nonnegative(4*a-u,4*b-v)
    assert nonnegative(a*scale**2-u**3-6*u*v*v, b*scale**2-3*u*u*v-2*v**3)

count = full = 0
for m in supports:
    for A,B,C,D in product(range(2),range(2),range(2),range(4)):
        P = [A*((x&3)==3) + B*((x&5)==5) + C*((x&6)==6) + D*(x==7) for x in V]
        W = scores(m,P)
        assert all(nonnegative(u,v) and nonnegative(scale-u,-v) for u,v in W)
        for t,dests in cases:
            u,v = W[t]
            for dest in dests:
                check(u,v,*W[dest])
                count += 1
            if m == 255 and (2*u,2*v) == (scale,0):
                full += 1
assert full > 0
print(len(supports),"support representatives, 32 phase choices per support")
print(len(forms),"symmetric forms,",len(balanced),"balanced")
print(7*len(cubes),"phase-generator identities")
print(count,"explicit corrections checked")
print(full,"full-support representative pairs attaining the positive-rank cap")
print(9**8 * len(forms),"function and form pairs covered by the stated reductions")
# The sharp example in dimensions 2, 4 and 6, by counting zero slices.
for r in range(1,4):
    n = 4**r
    def annihilates(a,b):
        for j in range(r):
            x,y = (a>>(2*j))&3,(b>>(2*j))&3
            if (x&y&1) or ((x*(y>>1) ^ y*(x>>1))&1):
                return False
        return True
    total = sum(annihilates(a,b) for a,b in product(range(n),repeat=2))
    assert total * 2**r == n*n
    print("rank",2*r,"zero slices",total,"of",n*n)

# Candidate witnesses pass the larger published Lean exponents only.
# For f=1 one diagonal coordinate contributes 3/4 to the powered average.
assert sum((-1)**(a*b*c) for a,b,c in product(range(2),repeat=3)) == 6
for j,weak,strong in [(240,104,97),(1400,584,577)]:
    assert 3**j * 2**weak > 4**j > 3**j * 2**strong
    print(f"2^(-{weak}) < (3/4)^{j} < 2^(-{strong})")

# Full powered averages on a projected cubic F(x) = x0*x1*x2.
# All base points and directions, including degeneracies. A coordinate
# of a 3-vector is encoded as a digit in base p.
for p in (2,3):
    n = p**3
    group = range(n)
    def digits(x):
        return x%p, (x//p)%p, x//(p*p)
    def plus(x,y):
        a,b,c = digits(x)
        d,e,f = digits(y)
        return (a+d)%p + p*((b+e)%p) + p*p*((c+f)%p)
    def polar(a,b,c):
        s,x,y = digits(a)
        t,u,v = digits(b)
        w,z,h = digits(c)
        return (s*(u*h+v*z) + t*(x*h+y*z) + w*(x*v+y*u))%p
    def delta(T,a):
        return [(T[y]-T[x])%p for x,y in enumerate(add[a])]
    add = [[plus(a,b) for b in group] for a in group]
    values = [x*y*z%p for x,y,z in map(digits,group)]
    hist = [0]*p
    for a,b in product(group,repeat=2):
        d = delta(delta(values,a),b)
        for c in group:
            h = polar(a,b,c)
            assert delta(d,c) == [h]*n
            assert polar(a-a%p,b-b%p,c-c%p) == 0
            hist[h] += n
    assert len(set(hist[1:])) == 1
    # The sum of all nontrivial p-th roots is -1.
    numerator = hist[0] - hist[1]
    L = p*p
    isotropic = sum((2*x*y)%p == 0 for x,y in product(range(p),repeat=2))
    assert numerator*(p**2)*(p*L*L) == n**4 * (
        L*L+(p-1)*L+2*(p-1)*p*L+(p-1)**2*p*isotropic)
    assert numerator*p**3 >= n**4
    print(f"p={p}, {n**4} projected cubes, numerator {numerator}, denominator {n**4}")
