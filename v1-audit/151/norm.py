"""Note 151. Exact small network and spectral checks. Standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


# The two-leaf OR used in Norm.md. The actual reflection is conjugated
# by diag(sqrt(2),sqrt(6),1,sqrt(6),sqrt(6)) to keep the entries rational.
# Detaching one leaf gives a size budget of three in either state.
detached = Q(1, 2)
true = 1 + (1 + 2)
c2 = Q(1, true)
loop = Q(1, 2) / (Q(1, 2) + true)
assert (detached, c2, loop) == (Q(1, 2), Q(1, 4), Q(1, 9))
# The active block is I - 2 vv^t, with signs (+,+,-).
squares = ((1-loop)*c2, (1-loop)*(1-c2), loop)
assert tuple(9*x for x in squares) == (2, 6, 1)
metric = (2, 6, 1, 6, 6)
start = (0, 0, 1, 0, 0)


def reflect(v):
    a, p, e, b, h = v
    z = Q(2*(2*a + 6*p - e), 9)
    return a-z, p-z, e+z, h, b


basis = [tuple(int(i == j) for i in range(5)) for j in range(5)]
for x, y in product(basis, repeat=2):
    assert reflect(reflect(x)) == x
    assert sum(w*u*v for w, u, v in zip(metric, reflect(x), reflect(y))) == sum(
        w*u*v for w, u, v in zip(metric, x, y))


def moment(a, b, t):
    v = start
    total = [0]*5
    lag = 0
    for j in range(t):
        assert sum(w*x*x for w, x in zip(metric, v)) == 1
        total = [x+y for x, y in zip(total, v)]
        lag += (1 if not j else 2)*(t-j)*v[2]
        r, p, e, s, h = reflect(v)
        v = ((2*a-1)*r, h, e, (2*b-1)*s, p)
    norm2 = sum(w*x*x for w, x in zip(metric, total))
    assert norm2 == lag
    return norm2 / t**2


def add(*ps):
    out = {}
    for p in ps:
        for k, v in p.items():
            out[k] = out.get(k, 0)+v
    return {k: v for k, v in out.items() if v}


def scale(k, p):
    return {i: k*v for i, v in p.items()}


def sign(p, j):
    return add(scale(-1, p), {tuple(a+(i == j) for i, a in enumerate(k)): 2*v for k, v in p.items()})


def symbolic(d):
    # No reduction modulo z_i^2 = z_i. Retain the full monomial coefficients.
    v = [{(0, 0): Q(1)} if t else {} for t in start]
    poly = {}
    for j in range(d+1):
        a, p, e, b, h = v
        assert max(map(sum, e), default=0) <= max(0, j-1)
        assert sum(map(abs, e.values())) <= 15**j
        poly = add(poly, scale(Q((1 if not j else 2)*(d+1-j), (d+1)**2), e))
        z = scale(Q(2, 9), add(scale(2, a), scale(6, p), scale(-1, e)))
        v = [sign(add(a, scale(-1, z)), 0), b, add(e, z), sign(h, 1), add(p, scale(-1, z))]
    return poly


def evaluate(p, a, b):
    return sum(c*a**i*b**j for (i, j), c in p.items())


def spectral(table):
    return sum(abs(sum(v*(-1)**(i*x+j*y) for (x, y), v in table.items())) for i, j in product(range(2), repeat=2))/4


assert 129**2 < 207*100 and 15**129 < 2**510 and 5**129 < 2**300
d = isqrt(129**2 * 2 // 100)
assert d == 18
poly = symbolic(d)
weight = sum(map(abs, poly.values()))
degree = max(map(sum, poly))
assert degree <= d and weight <= 15**d
print('states, monomials, degree', d+1, len(poly), degree)
print('unreduced polynomial weight', weight)
inputs = list(product(range(2), repeat=2))
values = {}
for a, b in inputs:
    p = moment(a, b, d+1)
    assert p == evaluate(poly, a, b)
    assert 0 <= p <= 1 and abs(p - (a | b)) <= Q(1, 3)
    values[a, b] = p
    print('leaf values', a, b, 'output', p)
table = {(x, y): values[x ^ y, y] for x, y in inputs}
norm = spectral(table)
assert Q(105, 100) < norm < Q(106, 100) and max(table.values()) < 1
assert norm == spectral(values)
gap = min(table[x, y] for x, y in inputs if x or y) - Q(2, 3)
assert Q(17, 100000) < gap < Q(18, 100000)
print('smallest accepting value minus 2/3', gap)
print('spectral norm after XOR and second-bit substitution', norm)


def affine(form, x, y):
    i, j, c = form
    return (x*i+y*j+c) % 2


forms = list(product(range(2), repeat=3))
target = [x | y for x, y in inputs]
assert all([affine(f, x, y) for x, y in inputs] != target for f in forms)
count = 0
for f, g in product(forms, repeat=2):
    tbl = {(x, y): values[affine(f, x, y), affine(g, x, y)] for x, y in inputs}
    assert spectral(tbl) <= norm
    count += 1
print('ordered affine substitutions including constants and complements', count)
