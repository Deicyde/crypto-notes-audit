"""Exact sparse partial traces for a tight complex input to Note 220."""
from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product

# Gaussian integers. All vector entries have a common modulus suppressed
# and a phase stored as the exponent of i modulo four.
units = [(1, 0), (0, 1), (-1, 0), (0, -1)]


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def mul(a, b):
    return a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def scale(M, c):
    return {ij: (x*c, y*c) for ij, (x, y) in M.items()}


def bar(M):
    return {ij: (x, -y) for ij, (x, y) in M.items()}


def plus(M, i, j, z):
    val = add(M.get((i, j), (0, 0)), z)
    if val == (0, 0):
        M.pop((i, j), None)
    else:
        M[i, j] = val


def mm(L, R):
    by_row = defaultdict(list)
    for (k, j), y in R.items():
        by_row[k].append((j, y))
    ans = {}
    for (i, k), x in L.items():
        for j, y in by_row[k]:
            plus(ans, i, j, mul(x, y))
    return ans


def gram(v, keep, conjugate=True):
    """Partial trace of an unnormalized vector. Keep indices in given order."""
    rest = sorted(set(range(len(next(iter(v)))))-set(keep))
    groups = defaultdict(list)
    for word, k in v.items():
        groups[tuple(word[j] for j in rest)].append((tuple(word[j] for j in keep), k))
    mat = {}
    for vals in groups.values():
        for (i, k), (j, l) in product(vals, repeat=2):
            plus(mat, i, j, units[(k-l if conjugate else k+l) % 4])
    return mat


def flat(v, keep, bits):
    M = gram(v, keep)
    assert sum(x for (i, j), (x, y) in M.items() if i == j) == len(v)
    assert scale(mm(M, M), 2**bits) == scale(M, len(v))
    return M


groups = [range(6), range(6, 12), range(12, 20), range(20, 28)]
gam = (16, 17, 24, 25)  # c5,c6,d5,d6
U = [j for j in range(28) if j not in gam]
V = range(24, 48)
orig = [U.index(j) for j in (0, 6, 12, 20)]
keep = orig + [j+24 for j in orig]
bits = list(product(range(2), repeat=3))
omega = {}
for x, z, w in bits:
    for p, q, t in bits:
        word = [2*x+z]*6 + [w]*6 + [x]*16
        word[0], word[12], word[16] = 4*x+2*z+p, 2*x+q, 2*x+t
        omega[tuple(word)] = (p*(-1)**z + (q+t)*(-1)**x) % 4
assert len(omega) == 64
terms = 0
for f, group in enumerate(groups):
    h = 2 if f == 0 else 1
    for i, j in permutations(group, 2):
        flat(omega, [j], h)
        flat(omega, [i, j], h)
        terms += 1
    # The four tested marginals, each proportional to a support projector.
    proj = flat(omega, group[:len(group)//2], h)
    assert (not mm(proj, bar(proj))) == (f in (0, 2))
assert terms == 172
print('input amplitudes', len(omega), 'zero directed conditionals', terms)

# Direct contraction over all four glued systems, before the common test scalar.
R = flat(omega, U, 1)
assert not gram(omega, U, False)
assert all(a % 2 == b % 2 == 0 for a, b in R.values())
xi = {i+j: units.index((a//2, b//2)) for (i, j), (a, b) in R.items()}
norm2 = Fraction(4*len(xi), len(omega)**2)
assert norm2 == Fraction(1, 2)
assert all(xi[j+i] == (-xi[i+j]) % 4 for i, j in R)
print('glued amplitudes', len(xi), 'norm squared', norm2, 'Bell probability', norm2/32)
flat(xi, V, 1)
flat(xi, orig[:2]+list(V), 3)
for j in orig[2:]:
    flat(xi, [j, j+24], 1)
for j in orig:
    left, right = gram(xi, [j]), gram(xi, [j+24])
    assert left == bar(right)
    assert (not mm(left, right)) == (j in (orig[0], orig[2]))
print('mirror and joint cuts 1 3, both agreement cuts 1, orthogonal labels a c')

# Construct the proposed target independently. The last five registers purify
# the classical distribution, so retaining only the first eight gives a mixture.
target = {}
for x, z, w, r, s in product(range(2), repeat=5):
    for p, q, t, u in product(range(2), repeat=4):
        word = (4*x+2*z+p, w, 2*x+q, x, 4*x+2*r+t, s, 2*x+u, x, x, z, w, r, s)
        target[word] = (p*(-1)**z - t*(-1)**r + (q-u)*(-1)**x) % 4
assert len(xi) == len(target)
info = ['xz', 'w', 'x', 'x', 'xr', 's', 'x', 'x']
H = {}
for mask in range(256):
    pos = [i for i in range(8) if (mask >> i) & 1]
    h = len(set(''.join(info[i] for i in pos)))
    M = flat(xi, [keep[i] for i in pos], h)
    assert M == gram(target, pos)
    H[mask] = h
a, b, c, d, ap, bp = [1 << j for j in range(6)]


def I(i, j, k=0):
    return H[i|k]+H[j|k]-H[i|j|k]-H[k]


assert I(a, b)+2*I(c, d, a)+I(c, d, b)+I(a, c, d)+I(a, d, c)-I(c, d) == 0
assert I(a|b, ap|bp, c|d) == 0
print(len(H), 'restricted matrices equal the proposed mixture, ZY 0, conditional information 0')

# Enumerate the Section 7.2 claims on the 14 tested systems before restriction.
# Each key gives the reserved slot numbers in the same order as its labels.
slots = dict(a='1', b='1', c='1', d='1', ab='33', ac='11', ad='22',
             bc='23', bd='11', acd='222', bcd='233', abcd='1111')
s = dict(a=3, b=3, c=4, d=4)
D = {v: {(v, j) for j in range(1, s[v]+1)} for v in s}
tested = sorted(set.union(*D.values()))
assert len(tested) == 14
paper = formal = 0
counts = {W: [0, 0] for W in slots}
for mask in range(1 << len(tested)):
    J = {p for k, p in enumerate(tested) if mask >> k & 1}
    W = ''.join(v for v in s if D[v] & J)
    if W not in slots or any(len(D[v] & J) > s[v]-2 for v in W):
        continue
    paper += 1
    counts[W][0] += 1
    reserved = set(zip(W, map(int, slots[W])))
    for v in s:
        assert bool(D[v] & J) == bool(D[v] & reserved)
        assert D[v] - (J | reserved)
    if all(i == 1 or (i == 2 and v in 'cd') for v, i in J):
        formal += 1
        counts[W][1] += 1
assert (paper, formal) == (1655, 48)
print('tested subsets', 2**len(tested), 'printed cuts', paper, 'Naming.Shows cuts', formal)

for W, counts_W in counts.items():
    a = len(set(W) & set('ab'))
    c = len(set(W) & set('cd'))
    assert counts_W == [3**a * 10**c, 3**c]
    print(W, *counts_W)
