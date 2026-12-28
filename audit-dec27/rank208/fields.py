"""Direct size-two verification for Note 208 over F_5[u]/(u^2-2).

Field elements are integer pairs. There are no floating point operations
or numerical matrix ranks. The signed Gram determinants use integers.
"""
from itertools import combinations, permutations, product
from math import prod

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def determinant(a):
    n = len(a)
    return sum((-1)**sum(p[i] > p[j] for i, j in combinations(range(n), 2)) *
               prod(a[i][p[i]] for i in range(n)) for p in permutations(range(n)))


h = [[2, 0, 0], [0, 0, 1], [0, 1, 0]]
gram = [[2 if i == j else -int(abs(i-j) == 1) for j in range(4)] for i in range(4)]
dets = determinant(h), determinant([r[:3] for r in gram[:3]]), determinant(gram)
assert dets == (-2, 4, 5)
print("Integral determinants (traceless form, first three, full chain):", dets)


def add(*args):
    return tuple(sum(v) % 5 for v in zip(*args))


def neg(a):
    return -a[0] % 5, -a[1] % 5


def mul(a, b):
    return (a[0]*b[0]+2*a[1]*b[1]) % 5, (a[1]*b[0]+a[0]*b[1]) % 5


def const(n):
    return n % 5, 0


z, o, t = const(0), const(1), (0, 1)
f = list(product(range(5), repeat=2))
assert mul(t, t) == const(2)
assert not any(i*i % 5 == 2 for i in range(5))
assert all(a == z or any(mul(a, b) == o for b in f) for a in f)
print("2 is nonsquare in F5. Every nonzero pair in F25 has an inverse.")


def plus(*args):
    return tuple(add(*v) for v in zip(*args))


def minus(a):
    return tuple(map(neg, a))


def scale(s, a):
    return tuple(mul(s, x) for x in a)


def times(a, b):
    return tuple(add(*(mul(a[2*i+k], b[2*k+j]) for k in range(2)))
                 for i, j in product(range(2), repeat=2))


def matrix(x, y, w):
    return x, y, w, neg(x)


def rank(a):
    if mul(a[0], a[3]) != mul(a[1], a[2]):
        return 2
    return int(a != zero)


one = (o, z, z, o)
zero = (z,)*4
a = matrix(o, z, z)
b = matrix(const(2), o, const(2))
c = matrix(z, add(o, mul(const(3), t)), add(const(2), neg(t)))
d = matrix(z, neg(t), mul(const(2), t))
chain = [a, b, c, d]
for i, j in product(range(4), repeat=2):
    u, v = chain[i], chain[j]
    assert plus(times(u, v), times(v, u)) == scale(const(gram[i][j]), one)
for i, j in combinations(range(5), 2):
    interval = plus(*chain[i:j])
    assert times(interval, interval) == one
print("All 16 anticommutators and 10 nonempty intervals agree.")

# The masks list the entries at which 2P-I is a signed interval.
free = {0: plus(b, c), 3: plus(c, d), 5: plus(a, b), 6: minus(plus(a, b, c, d)),
        9: minus(plus(a, b, c)), 10: a, 17: minus(plus(b, c, d)), 20: d, 27: b, 29: c}
high = {11, 13, 14, 16, 19, 21, 22, 23, 30}
assert set(free).isdisjoint(high)
values = [scale(const(3), plus(one, free[i])) if i in free else (one if i in high else zero)
          for i in range(32)]
for i, p in enumerate(values):
    assert times(p, p) == p
    assert rank(p) == (1 if i in free else 2 if i in high else 0)
print("32 pointwise idempotents with rank counts (0,1,2):",
      tuple(sum(rank(p) == k for p in values) for k in range(3)))

coefficients = values[:]
for bit in (1, 2, 4, 8, 16):
    for i in range(32):
        if i & bit:
            coefficients[i] = plus(coefficients[i], minus(coefficients[i ^ bit]))
assert all(c == zero for i, c in enumerate(coefficients) if i.bit_count() > 3)
assert any(c != zero for i, c in enumerate(coefficients) if i.bit_count() == 3)
for i, p in enumerate(values):
    assert plus(*(c for j, c in enumerate(coefficients) if i & j == j)) == p
print("The multilinear matrix has degree exactly 3 and evaluates back to every entry.")
