"""Note 211, Lemma 5.2. Compare the original and smaller cutoffs over F4."""
if not __debug__:
    raise RuntimeError("Run without Python optimization.")

from itertools import product

# Represent a + b*w by a + 2*b, where w^2 = w+1 in characteristic 2.
K = range(4)
times = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
assert all(set(times[x]) == set(K) for x in (1, 2, 3))
for x, y, z in product(K, repeat=3):
    assert times[x][y] == times[y][x]
    assert times[x][times[y][z]] == times[times[x][y]][z]
    assert times[x][y ^ z] == (times[x][y] ^ times[x][z])


def value_and_slope(coeff, t):
    """Horner evaluation at t+e where e^2 = 0. Coefficients start at degree zero."""
    a = b = 0
    for c in reversed(coeff):
        a, b = times[t][a] ^ c, times[t][b] ^ a
    return a, b


def solutions(cutoff):
    # For L = [t,1,1], tx + y + z = 0 forces x's leading coefficient
    # to vanish and then determines z. Enumerate every remaining choice.
    for c in product(K, repeat=2*cutoff-1):
        x = c[:cutoff-1] + (0,)
        y = c[cutoff-1:]
        z = tuple(a ^ b for a, b in zip((0,) + x[:-1], y))
        assert all(a ^ b ^ c == 0 for a, b, c in zip((0,) + x, y + (0,), z + (0,)))
        yield x, y, z


def evaluate(cutoff):
    # Every polynomial of degree <= cutoff is a product Lf. Use y
    # for the terms of degree < cutoff, and tx for the leading term.
    products = list(product(K, repeat=cutoff+1))
    images = {tuple(value_and_slope(g, t)[0] for t in K) for g in products}
    assert len(images) == 4**min(4, cutoff+1)
    print(f"Cutoff {cutoff}: {len(products)} products give {len(images)} evaluation tables.")
    sol = list(solutions(cutoff))
    assert len(set(sol)) == 4**(2*cutoff-1)
    print(f"  Solutions: {len(sol)}")
    jets = []
    for t in K:
        js = {tuple(value_and_slope(g, t) for g in f) for f in sol}
        points = {tuple(pair[0] for pair in j) for j in js}
        assert len(points) == 4**2 and len(js) == 4**(3 if cutoff == 2 else 4)
        assert len(points) >= 4**1 and len(js) >= 4**2
        print(f"  Point {t}: {len(points)} values, {len(js)} first-order values.")
        jets.append(js)
    return jets


d, B, Q, delta = 1, 4, 4, 1
C = B - 2*delta
assert 4*d*delta == B and C == 2 and C + delta <= Q < B + delta
small = evaluate(C)
full = evaluate(B)
assert all(a < b for a, b in zip(small, full))
print("At all four points, the smaller space alone meets both bounds.")
print("Every first-order value it gives also occurs in the larger space.")
