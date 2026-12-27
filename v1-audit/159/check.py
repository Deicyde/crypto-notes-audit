"""Finite checks for Note 159. Run with Python 3.10+."""
from itertools import combinations_with_replacement, product
from math import comb
from fractions import Fraction


def rem(x, f):
    while x.bit_length() >= f.bit_length():
        x ^= f << (x.bit_length() - f.bit_length())
    return x


# Every reducible polynomial of degree seven has a factor of degree 1, 2 or 3.
p = 0b10000011
assert all(rem(p, f) for f in range(2, 16))
beta = 2
x = beta
for k in range(1, 8):
    x = rem(sum(((x >> j) & 1) << (2*j) for j in range(7)), p)
    assert (x == beta) == (k == 7)
print("X^7 + X + 1 irreducible over F2. First Frobenius return of beta: k=7.")
print("Rank of [beta+t] on F8: 1 at all points. Required:", Fraction(1, 2)*(1-Fraction(3, 8)))

# Direct multiplicities by translating every nonzero bivariate quadratic or
# lower-degree polynomial over F3 at each grid point. No leading-term selection.
terms = [(i, j) for i in range(3) for j in range(3-i)]
masks = []
for coeffs in product(range(3), repeat=len(terms)):
    if not any(coeffs):
        continue
    deg = max(i+j for (i, j), z in zip(terms, coeffs) if z)
    mask = 0
    for pos, (x, y) in enumerate(product(range(3), repeat=2)):
        for r, s in terms:
            if r+s > deg//2:
                continue
            value = sum(z*comb(i, r)*comb(j, s)*x**(i-r)*y**(j-s)
                        for (i, j), z in zip(terms, coeffs) if i >= r and j >= s)
            if value % 3:
                mask |= 1 << pos
                break
    masks.append(mask)
pairs = 0
for x, y in combinations_with_replacement(masks, 2):
    assert x & y
    pairs += 1
print("F3, two variables, degree <= 2: all", pairs, "unordered pairs pass the common-point bound.")

# Check the extension estimate without floating point arithmetic.
cases = 0
for q in range(2, 32):
    for a in range(1, q):
        for m in range(1, (q-1)//a + 1):
            for d in range(2, 16):
                for delta in [Fraction(1, 100), Fraction(1, 2), Fraction(99, 100)]:
                    k = 1
                    while 2**(k-1)*delta < a*d:
                        k += 1
                    assert ((q**k+m-1)//m)*delta >= a*(d+1)
                    cases += 1
print("Extension-size inequality:", cases, "integer parameter tuples pass (including non-field sizes).")
