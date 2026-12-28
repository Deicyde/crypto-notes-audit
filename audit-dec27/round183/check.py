"""Exact finite tests. All exponent comparisons are on integers or Fractions."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("run with Python assertions enabled")


def data(g):
    assert 0 < g <= 1
    a, b = g.numerator, g.denominator
    d = (8 * b + a - 1) // a
    q = 2**d
    delta = F(4, d)
    kappa = delta / 2
    mu = F(q * q - 1, 6)
    eta_log_two = kappa**2 / (2 * q**4 * d)
    return d, q, delta, kappa, mu, eta_log_two * g / 2


def comparisons(d, q, m, distance):
    return (distance != 0 and d * distance < 2 * m,
            d * abs(6 * distance - (q*q - 1) * m) >= 6 * m)


def floor_grid_index(n, q):
    # Evaluate the source's Nat.log(q,n) + 1, with log(q,0) = 0.
    m = 1
    while n >= q:
        n //= q
        m += 1
    return m


parameters = sorted({F(a, b) for b in range(1, 33) for a in range(1, b + 1)})
powers = samples = tests = ties = 0
for g in parameters:
    a, b = g.numerator, g.denominator
    d, q, delta, kappa, mu, s = data(g)
    assert 8 <= d and 8 <= d*g < 8+g
    assert g/3 <= delta <= g/2 and 4/delta == d
    assert s == g / (d**3 * q**4)
    # Compare after taking the positive integer power a to remove all roots.
    u_a = 2**(32*b)
    assert u_a <= q**(4*a) < 16**a * u_a
    lo = (512*s)**a * u_a
    hi = (11664*s)**a * u_a
    assert lo <= g**(4*a) < hi
    assert (lo == g**(4*a)) == (d*g == 8)
    powers += (d*g == 8)
    for n in (0, 1, q-1, q, q+1, q**2-1, q**2, q**2+1):
        m = floor_grid_index(n, q)
        assert (n == 0 and m == 1) or (0 < n and q**(m-1) <= n < q**m <= q*n)
        if n == q or n == q**2:
            assert q**m == q*n
        samples += 1
    for m in range(1, 2*d + 2):
        h = (2*m)//d
        assert h <= kappa*m < h+1
        distances = {0, h, h+1}
        for sign in (-1, 1):
            cut = mu*m + sign*kappa*m/2
            base = cut // 1
            distances.update((base-1, base, base+1))
        for distance in sorted(distances):
            near, kept = comparisons(d, q, m, distance)
            assert near == (0 < distance < kappa*m)
            assert kept == (kappa*m/2 <= abs(distance-mu*m))
            if abs(distance-mu*m) == kappa*m/2:
                assert kept
                ties += 1
            tests += 1

print("distinct rational margins =", len(parameters), "exact upper factors =", powers)
print("grid sizes =", samples, "distance tests =", tests, "kept ties =", ties)
for g in [F(1), F(9, 10), F(3, 8), F(1, 4)]:
    d, q, delta, kappa, mu, s = data(g)
    print("g, d, q, delta, s*ln(2) =", g, d, q, delta, s)
assert data(F(1, 4))[-1] == F(1, 2**145)
assert data(F(1))[-1] == F(1, 2**41)

# Genuine points of the d=8, m=8 grid, paired with the origin.
points = [(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 1),
          (0, 3, 207, 211), (0, 0, 206, 212), (0, 1, 206, 212)]
expected = [(0, False, True), (1, True, True), (2, False, True),
            (87379, False, True), (87380, False, False), (87381, False, True)]
for point, answer in zip(points, expected, strict=True):
    v = point + (0, 0, 0, 0)
    assert all(0 <= digit < 256 for digit in v)
    distance = sum(digit**2 for digit in v)
    near, kept = comparisons(8, 256, 8, distance)
    assert (distance, near, kept) == answer
    print("point, distance, near, kept =", v, distance, near, kept)
