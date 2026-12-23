"""Note 211, Lemma 5.2. Exhaust the bounded solutions over a four-element field."""

if not __debug__:
    raise RuntimeError("Run this check without Python optimization.")

from itertools import product

# K = F_2[w]/(w^2+w+1), encoding a + b*w by a + 2*b.
# Addition and subtraction are both XOR.
K = range(4)


def mul(x, y):
    z = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
    return z ^ 0b111 if z & 4 else z


assert all(any(mul(x, y) == 1 for y in K) for x in K if x)
Q = B = 4
d = eta = delta = 1
n = 3
assert 0 < eta <= 1 and B % 2 == 0 and 2 <= B <= Q
assert 4 * d * delta <= eta * B
assert 2 * B > Q and B + delta > Q
print("B, field size, 2B, B+delta:", B, Q, 2 * B, B + delta)


def jet(f, a):
    """Return the two coefficients of f(a+e) for e^2 = 0."""
    u = v = 0
    for c in reversed(f):
        u, v = mul(u, a) ^ c, mul(v, a) ^ u
    return u, v


def Lf(f):
    """Coefficients in increasing order of t*f1 + f2 + f3."""
    x, y, z = f
    return tuple(a ^ b ^ c for a, b, c in zip((0,) + x, y + (0,), z + (0,)))


zero = (0,) * B
witness = ((0, 0, 0, 1), (0, 1, 0, 0), zero)
g = Lf(witness)
assert g == (0, 1, 0, 0, 1)  # t^4 - t in characteristic 2
assert all(jet(g, a) == (0, 1) for a in K)
print("Nonzero product coefficients:", g)
print("Product values:", [jet(g, a)[0] for a in K])


# For Lf=0 the cubic coefficient of x must vanish. Then x and y
# determine z = tx + y uniquely, leaving seven free coefficients.
def solutions():
    for c in product(K, repeat=7):
        x = c[:3] + (0,)
        y = c[3:]
        z = tuple(a ^ b for a, b in zip((0,) + c[:3], y))
        f = x, y, z
        assert Lf(f) == (0,) * (B + 1)
        yield f


vectors = list(solutions())
assert len(set(vectors)) == Q**7
print("Polynomial solutions:", len(vectors))
# L(a) has rank one for every a since its second entry is 1.
rho = 1
bound = n - (1 + eta) * rho
for a in K:
    jets = {tuple(jet(p, a) for p in f) for f in vectors}
    points = {tuple(pair[0] for pair in j) for j in jets}
    assert len(points) == Q**2 and len(jets) == Q**4
    assert 2 >= bound and 4 >= 2**d * bound
    print(f"Field element {a}: {len(points)} values, {len(jets)} jets")
print("Dimensions 2 and 4. Required lower bounds:", bound, 2**d * bound)
