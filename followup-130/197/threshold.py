"""Find the first power-of-two length in the range of Note 197, Theorem 1.1.

Only the constants and the exponent of the length are represented as integers.
No floating-point logarithms are used. Run with assertions enabled.
"""
from fractions import Fraction

if not __debug__:
    raise SystemExit("Run without -O")

c0, c1 = 100000, 45
c2 = 7 * c1 * (2 * c0 + 3)
C2 = 24 * (32 * (7 * c1 * c0)) + 6
a = 8 * c2 + 2
C = max(1, C2) * (2 * a)
assert C >= 2 * (2 * a)
print(f"c2={c2} C2={C2} a={a} C={C} 1/c={2*a}")


def log_bounds(z, terms=50):
    """Enclose ln(z) using atanh and a geometric upper bound on the tail."""
    assert isinstance(z, Fraction) and 1 <= z <= 2
    t = (z - 1) / (z + 1)
    p = t
    lo = Fraction(0)
    for j in range(terms):
        lo += 2 * p / (2 * j + 1)
        p *= t * t
    hi = lo + 2 * p / ((2 * terms + 1) * (1 - t*t))
    return lo, hi


den_lo, den_hi = log_bounds(Fraction(2))


def excess(q):
    """Enclose q - C² log₂(q) by normalizing q to [1,2)."""
    shift = q.bit_length() - 1
    lo, hi = log_bounds(Fraction(q, 2**shift))
    return q - C**2 * (shift + hi / den_lo), q - C**2 * (shift + lo / den_hi)


left, right = 2**135, 2**136
assert left < C**2 * 135 and right > C**2 * 136
while right - left > 1:
    mid = (left + right) // 2
    lo, hi = excess(mid)
    if lo > 0:
        right = mid
    else:
        assert hi < 0
        left = mid

assert excess(left)[1] < 0 < excess(right)[0]
for q in (left, right):
    lo, hi = excess(q)
    scale = 10**6
    print(f"q={q}  {lo*scale//1} <= 10^6 * excess <= {-(-hi*scale//1)}")
print("First admissible integer exponent above 1000000 =", right)

# The log2 gap from n to the threshold is delta / (1 + sqrt(1-delta/q)).
delta_lo, delta_hi = excess(right)
assert 2 * Fraction(3, 10) < delta_lo
assert 1 - delta_hi / right > Fraction(99, 100)**2
assert delta_hi < Fraction(199, 100) * Fraction(31, 100)
assert 4**100 * 2**31 < 5**100
assert 16**10 < 2**3 * 13**10
print("At the first such power of two, 4/5 < threshold/n < 13/16")
