"""Reduced-alphabet verification of the new CP row construction, no dependencies."""
from collections import Counter
from itertools import combinations, product

k, L = 2, 16
M, s = 1 << k, 5*L//8
r = L*M//2
H = r**3 - 6*r*r + 4
copies = list(product(range(L), repeat=3))
residues = list(product(range(M), repeat=3))
primary = sorted(product(range(s), repeat=3), key=lambda c: (sum(c) % s, c))
rank = dict(zip(primary, range(len(primary))))
def pack(z):
    return (z[0]*M + z[1])*M + z[2]
def wanted(c, z):
    """Twice the unnormalized weight."""
    marks = [i for i in range(3) if c[i] in (s, s+1)]
    if not marks:
        return 2*int(c in rank and rank[c]*M**3 + M**3 - 1 - pack(z) < H)
    if any(z[i] != M-1 for i in marks):
        return 0
    if len(marks) == 3:
        return int((sum(c)-3*s) % 2 == 0)
    low = [(c[i],z[i]) for i in range(3) if i not in marks]
    return 2*int(len(marks) == 1 and all(q < L//2 for q,_ in low) and any(t != (0,0) for t in low))

def minimal(masks):
    return [a for a in masks if not any(b != a and b & a == b for b in masks)]
def compiler(c):
    """Each integer mask specifies just the bits that must vanish."""
    if c in rank:
        first = max(0, min(M**3, M**3*(rank[c]+1) - H))
        if first == M**3:
            return [0]
        return minimal([((M**3 - 1) ^ first) & ~((1<<i)-1) | (1<<i)
                        for i in range(3*k) if (first>>i) & 1])
    marks = [i for i in range(3) if c[i] in (s, s+1)]
    others = [i for i in range(3) if i not in marks]
    masks = [1 << ((2-i)*k+b) for i in marks for b in range(k)]
    if len(marks) == 3 and (sum(c)-3*s)%2 == 0:
        return masks
    if len(marks) == 1 and all(c[i] < L//2 for i in others):
        if all(c[i] == 0 for i in others):
            masks.append(sum((M-1) << ((2-i)*k) for i in others))
        return masks
    return [0]

laws = Counter()
counts = Counter()
filters = 0
for c in copies:
    masks = compiler(c)
    filters += len(masks)
    for mask in masks:
        # A private row witnesses this filter even after all the others.
        assert sum((m & ~mask) == 0 for m in masks) == 1
    for z in residues:
        wt = wanted(c,z)
        assert bool(wt) == all(pack(z) & m for m in masks)
        counts[wt] += 1
        if wt:
            q = tuple(zip(c,z))
            for j in range(4):
                for idx in combinations(range(3), j):
                    laws[tuple((i,q[i]) for i in idx)] += wt
assert counts[1] == 4 and counts[2] == r**3-2
assert laws[()] == 2*r**3
assert all(v <= 2*r**(3-len(a)) for a,v in laws.items())
print('reduced k, L, M, r', k,L,M,r)
print('triples checked',sum(counts.values()),'filters with private rows', filters)
print('ordinary, special, total weight',counts[2],counts[1],laws[()]//2)
print('max doubled masses', [max(v for a,v in laws.items() if len(a)==j) for j in range(4)])

special = [c for c in copies if wanted(c,(M-1,)*3)==1]
for t in (2,3,4):
    for sub in combinations(special,t):
        forced = {(i,c[i]) for c,d in combinations(sub,2) for i in range(3) if c[i]==d[i]}
        assert len(forced) == t*(t-1)//2 > t-2
print('all 11 candidate special subsets ruled out')
for p in range(M):
    assert ((2*M-p)>>k)&1 == int(p>0)
    assert sorted((p-v)%M for v in range(M)) == list(range(M))
    for v in range(M):
        for match in (False,True):
            u = 2*M + p-v if match else 0
            assert ((u>>k)&1)+((u>>(k+1))&1) == match
            assert u%M == ((p-v)%M if match else 0)
assert sum(((2*M-q)>>k)&1 == 0 for q in range(2*M)) == M
print('start, move and column bit identities passed')
# The six start variables and one nonnegative mask term.
cases = list(product((0,1),repeat=7))
def lines(x):
    a,b,c,d,e,f,h = x
    return a<=d, b<=e, c<=f, a+b<=d+e+h, a+b+c<=d+e+f+h
table = list(map(lines, cases))
assert all((not (a and b) or g) and (not (g and c) or q) for a,b,c,g,q in table)
assert all(any(t[i] and t[j] and not t[4] for t in table) for i in range(3) for j in range(3))
print('two semantic implications checked on',len(cases),'cases and all ordered premise pairs excluded')

# Conservative integer bounds for one full-sized game, without listing its rows.
w = 256
ell = (w - 1).bit_length()
k = 8*w*ell
n, M = k+1, 1 << k
L = 320*n*w*w*ell
s, N, r = 5*L//8, 1+(w+1)*n, L*M//2
theta_base = 4*N*L + 4
assert w >= 4 and 6*w <= n and k < n and L % (8*n*w) == 0
# ln b <= log2 b < bit_length(b)
assert 22*n*w*w*theta_base.bit_length() <= L
assert theta_base**w > 4
assert w*(4*N+2)**w * (1 << (k//2)) <= M
assert r**3-6*r**2+4 < (s*M)**3
for j in (1,2):
    d = 3-j
    # Exact common-denominator form of 2d/r + (4/5)^j + (5/4)^d/s < 1
    assert 2*d*5**j*4**d*s + 4**j*r*4**d*s + 5**d*r*5**j < r*5**j*4**d*s
T = 4*N*L**2
bits_filter = 4*(L-1)*(w+2) + 6*k
max_filters = (3*k+1)*L**3
semantic = 3+max_filters+2
ordinary = 3+T+max_filters*(2*bits_filter+2)+3
assert max(T,bits_filter)+3 < 1 << (k//2)
assert max(ordinary,semantic) < 1 << (w-3)
assert (L-6)*(1 << w) > 4*L*T  # 1-3/L-T*2^(1-w) > 1/2
assert T+2 < M and w+2 <= n
print('standard w, k, L, N',w,k,L,N)
print('prefix upper bounds below powers of two, semantic, ordinary, cutoff',
      semantic.bit_length(), ordinary.bit_length(), w-3)
print('integer checks passed for admissibility, scores, margins, row and column densities')
