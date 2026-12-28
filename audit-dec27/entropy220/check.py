"""Exact sparse certificate on the actual labels. Python 3.10+, no dependencies."""
from collections import Counter
from fractions import Fraction
from itertools import product

families = [[1 << i for i in range(lo,hi)] for lo,hi in ((0,6),(6,12),(12,20),(20,28))]
a, b, c, d = (f[0] for f in families)
e, u, v, w, z = families[0][1:]
all28 = (1 << 28) - 1
all27 = all28 ^ e
C = 10**5


def combine(*parts):
    out = Counter()
    for scale, form in parts:
        for key, val in form.items():
            out[key] += scale * val
    return {key: val for key, val in out.items() if key and val}


def row(positive, negative=()):
    return combine((1, Counter(positive)), (-1, Counter(negative)))


def ssa(x,y,t):
    assert not (x&y or x&t or y&t)
    return row([x|t, y|t], [x|y|t, t])


def wm(x,y,t):
    assert not (x&y or x&t or y&t)
    return row([x|y, x|t], [y, t])


def down(form):
    """Replace an entropy involving e by the complementary entropy."""
    return combine(*[(c, {all28 ^ x if e&x else x: 1}) for x,c in form.items()])


def kind27(kind,x,y,t):
    """Only the selected WM rows and SSA rows of this certificate are needed."""
    if not ((x|y|t)&e):
        return kind, x,y,t
    assert kind is wm
    rest = all28 ^ (x|y|t)
    if e&x:
        return wm, rest,y,t
    if e&y:
        return ssa, x,rest,t
    return ssa, x,rest,y


def dual(rows):
    reduced = []
    orig = []
    counts = Counter()
    for weight, kind, x,y,t in rows:
        assert weight > 0 and (x|y|t) & ~all28 == 0
        form = kind(x,y,t)
        kind2, i,j,k = kind27(kind,x,y,t)
        assert (i|j|k) & ~all27 == 0
        transformed = kind2(i,j,k)
        assert down(form) == transformed
        orig.append((weight, form))
        reduced.append((weight, transformed))
        counts[kind2.__name__] += 1
    return combine(*orig), combine(*reduced), counts


def labelmask(x):
    return sum(1<<i for i,f in enumerate(families) if x & sum(f))


def rank(mask):
    if not mask:
        return 0
    if mask.bit_count() == 1:
        return 2
    return 3 if mask.bit_count() == 2 and mask != 3 else 4


def symm(x):
    return rank(labelmask(x)) + rank(labelmask(all28 ^ x)) - 4


def evaluate(form):
    return sum(val*symm(x) for x,val in form.items())


for i,j in product(range(16), repeat=2):
    assert rank(i) + rank(j) >= rank(i|j) + rank(i&j)
    if i & j == i:
        assert rank(i) <= rank(j)

assert symm(all28) == symm(0) == 0
assert symm(all27) == symm(e) == 2
assert all(symm(1<<i) == 2 for i in range(28))

zy = combine((1,ssa(a,b,0)), (2,ssa(c,d,a)), (1,ssa(c,d,b)), (1,ssa(a,c,d)),
             (1,ssa(a,d,c)), (-1,ssa(c,d,0)))
ordered = [(i,j) for f in families for i in f for j in f if i != j]
terms = [row([i|j],[j]) for i,j in ordered]
assert len(terms) == len(set(ordered)) == 172
assert all(not evaluate(cond) for cond in terms)
delta = combine(*[(1,term) for term in terms])
target = combine((1,zy), (C,delta))
assert all(labelmask(all28 ^ x) == 15 for x in set(zy) | set(delta))
assert evaluate(zy) == evaluate(target) == evaluate(down(target)) == -1
print("Families:", list(map(len, families)), "directed summands:",len(terms))
print("Symmetric witness: H(full 28)=0, H(full 27)=2, ZY=-1, Delta=0")
print("Normalized reduced value:", Fraction(evaluate(down(target)), symm(all27)))

# Sum of cycles on all peer lists certifies 2 Delta.
cycles = []
other = []
for f in families:
    for i in f:
        peers = [j for j in f if i!=j]
        pairs = [(1,wm,i,j,k) for j,k in zip(peers,peers[1:]+peers[:1])]
        cycles.extend(pairs)
        if i not in (a,e):
            other.extend(pairs)
D, d27, dc = dual(cycles)
assert D == combine((2,delta)) and d27 == down(D)

# 2*K plus the special a,e rows and twice all remaining rows.
K = [(1,a,b,0), (1,a,b,c), (1,a,b,d), (3,a,c,d), (3,a,d,c),
     (2,c,d,a), (1,c,d,b), (1,c,d,a|b)]
special = [(2,wm,a,b|c|d,u), (1,wm,a,v,w), (1,wm,a,w,z), (1,wm,a,z,v),
           (2,wm,e,a,u), (2,wm,e,a,v), (2,wm,e,w,z)]
cert = [(2*k,ssa,i,j,t) for k,i,j,t in K] + special + other
L, l27, lc = dual(cert)
assert L == combine((4,zy),(2,{e:1}),(2,delta))
assert l27 == down(L)
assert combine((1,l27),(2*C-1,d27)) == combine((4,down(target)),(2,{all27:1}))
assert not evaluate(l27) and not evaluate(d27)
assert all(not evaluate(kind(x,y,t)) for _,kind,x,y,t in cert+cycles)
print("Reduced rows for 4*ZY + 2*H(e) + 2*Delta:", dict(sorted(lc.items())))
print("Reduced rows for 2*Delta:",dict(sorted(dc.items())))
print("Exact 27-party certificate: 4*L_100000 + 2*S(full 27). Every row is tight.")
print("Nonzero coordinates:", len(down(target)), "in the reduced form,", len(l27), "in the first certificate.")
