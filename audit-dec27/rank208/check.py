"""Five-bit matrix and scalar checks using only integers and rational numbers."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

X = range(32)
T = (0, 3, 5, 6, 9, 10, 17, 20, 27, 29)
ONES = {11, 13, 14, 16, 19, 21, 22, 23, 30}
S = sorted(set(X) - set(T))
assert ONES <= set(S)
rank = [4 if x in ONES else 2 if x in T else 0 for x in X]

# A coefficient (a,b,c,d) means a + ib + sqrt(2)(c + id). Keep 4P integral.
def add(*args):
    return tuple(map(sum, zip(*args)))


def neg(x):
    return tuple(-a for a in x)


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f+2*(c*g-d*h), a*f+b*e+2*(c*h+d*g),
            a*g-b*h+c*e-d*f, a*h+b*g+c*f+d*e)


zero = (0, 0, 0, 0)
I = range(4)


def generator(k, i, j):
    # Entry of sqrt(2) times one of XI, YI, ZX, ZY, ZZ.
    t = -1 if j & 2 else 1
    u = -1 if j & 1 else 1
    dest = [j ^ 2, j ^ 2, j ^ 1, j ^ 1, j][k]
    if dest != i:
        return zero
    return [ (0,0,1,0), (0,0,0,t), (0,0,t,0), (0,0,0,t*u), (0,0,t*u,0) ][k]


# 4P = 2I + sqrt(2)(Gamma_start - Gamma_end) on the ten free entries.
intervals = {0:(1,3), 3:(2,4), 5:(0,2), 6:(4,0), 9:(3,0),
             10:(0,1), 17:(4,1), 20:(3,4), 27:(1,2), 29:(2,3)}
assert set(intervals) == set(T)


def entry(x, i, j):
    base = (rank[x] if i == j else 0, 0, 0, 0)
    if x not in intervals:
        return base
    a, b = intervals[x]
    return add(base, generator(a,i,j), neg(generator(b,i,j)))


def differences(table):
    out = list(table)
    for i in (1,2,4,8,16):
        for x in X:
            if x & i:
                out[x] = add(out[x], neg(out[x ^ i]))
    return out


for x in X:
    assert add(*(entry(x,i,i) for i in I)) == (4*rank[x],0,0,0)
    for i,j in product(I, repeat=2):
        a,b,c,d = entry(x,i,j)
        assert (a,-b,c,-d) == entry(x,j,i)
        assert add(*(mul(entry(x,i,k), entry(x,k,j)) for k in I)) == (4*a,4*b,4*c,4*d)
degrees = []
for i,j in product(I, repeat=2):
    p = differences([entry(x,i,j) for x in X])
    degrees.append(max((x.bit_count() for x in X if p[x] != zero), default=0))
assert max(degrees) == 3
print("32 exact Hermitian projections, entry degrees", Counter(degrees), "ranks", Counter(rank))

# Each of the six monomial coefficients above degree three must be zero
# in the chosen field. A common divisor >= 2 allows any prime dividing it.
def obstruction(f):
    p = differences([(x,) for x in f])
    return gcd(*(p[i][0] for i in X if i.bit_count() > 3))


def completions(ones):
    for values in product((0,1), repeat=10):
        f = [int(i in ones) for i in X]
        for i,y in zip(T,values):
            f[i] = y
        yield f,obstruction(f)


bad = Counter(g for f,g in completions(ONES))
assert bad == {1:1024}
print("All 1,024 scalar completions have gcd one across high coefficients.")

# Use a packet of total weight 256 for each flipped pin.
# In odd packets, the original 32 completions balance every free position.
# Bias just mask 3 to correct its deficit from the six even packets.
total = [0]*32
for j in S:
    answers = [(f,g) for f,g in completions(ONES ^ {j}) if g != 1]
    if j.bit_count()%2:
        assert len(answers) == 32 and all(g%2 == 0 for _,g in answers)
        counts = [sum(f[i] for f,_ in answers) for i in T]
        assert counts == [16]*10
        avg = [Q(sum(f[x] for f,_ in answers),32) for x in X]
        assert sum(abs(avg[x]-Q(rank[x],4)) for x in X)/32 == Q(1,32)
        for i in T:
            if i != 3:
                assert sum(f[i]*f[3] for f,_ in answers) == 8
        packet = [(f,11 if f[3] else 5) for f,_ in answers]
    else:
        assert len(answers) == 1 and answers[0][1] == 3
        packet = [(answers[0][0],256)]
    assert sum(w for _,w in packet) == 256
    for x in X:
        total[x] += sum(w*f[x] for f,w in packet)
error = [abs(Q(total[x],22*256)-Q(rank[x],4)) for x in X]
assert max(error) == Q(1,22) and all(error[i] == Q(1,22) for i in S)
assert error[3] == 0 and sum(error)/32 == Q(31,704)
print("Flipping one pin: 16 odd masks with 32 completions each, 6 even masks with 1 each.")
print("Best mean absolute error 1/32, best maximum error", max(error))

coeff = [sum(rank[x]*(-1)**((x&s).bit_count()) for x in X) for s in X]
levels = [Q(sum(abs(coeff[s]) for s in X if s.bit_count()==k),128) for k in range(6)]
lhs = sum(levels[k]/99**k for k in range(1,6))
assert levels == [Q(k,16) for k in (7,5,7,11,0,0)]
assert lhs == Q(4519,1411344) < min(levels[0],1-levels[0])
print("Real level masses", *(str(x) for x in levels))
print("Theorem 5.1 at 1/99:", lhs, "<", levels[0])
