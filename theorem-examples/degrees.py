"""Exact arithmetic for the degree terminology in note 217. Requires Python 3.10+."""
from fractions import Fraction
from itertools import product
from math import prod

if not __debug__:
    raise SystemExit("Enable Python assertions.")

m = n = 4
A = 8  # log2(64m)
weights = [1] + [2 ** (j - 1) for j in range(1, A + 1)]
denominator = sum(weights) ** m
assert sum(weights) == 256
assert all(weights[j] <= 2 * weights[j - 1] for j in range(1, A + 1))
positive = Fraction((sum(weights) - weights[0]) ** m, denominator)
assert positive >= Fraction(63, 64)
bound = Fraction(61, 64) * m * 2  # log2 m = 2
vertices = tuple(product((0, 1), repeat=n))
forms = [tuple(2 * x[i] - 1 for i in range(n)) for x in vertices]
assert all(all(a != 0 for a in row) for row in forms)
edges = [(x, y) for j, x in enumerate(vertices) for y in vertices[j + 1:]
         if sum(a != b for a, b in zip(x, y)) == 1]
assert len(edges) == n * 2 ** (n - 1)
assert all(any((2 * x[i] - 1) * (2 * y[i] - 1) < 0 for i in range(n)) for x, y in edges)

# Walsh characters indexed by all subsets of the four coordinates.
characters = [(sum(s), [(-1) ** sum(a * b for a, b in zip(x, s)) for x in vertices])
              for s in vertices]
ordinary = fourier = mass = max_degree = 0
for k in product(range(A + 1), repeat=m):
    weight = prod(weights[j] for j in k)
    mass += weight
    values = [prod(a ** power for a, power in zip(row, k)) for row in forms]
    # Each nonzero unnormalized Walsh coefficient witnesses its degree.
    support = [size for size, chi in characters
               if sum(s * p for s, p in zip(chi, values)) != 0]
    assert support == [sum(j % 2 for j in k)]
    max_degree = max(max_degree, support[0])
    ordinary += weight * sum(k)
    fourier += weight * support[0]
assert mass == denominator
ordinary, fourier = Fraction(ordinary, mass), Fraction(fourier, mass)
assert fourier == Fraction(85, 64) and max_degree == 4
assert ordinary == Fraction(1793, 64) and max_degree < bound <= ordinary
print(f"{len(edges)} edges sliced out of {len(edges)}. Checked {(A+1)**m} exponent vectors.")
print(f"All-positive probability {positive} >= 63/64. Both admissibility tests pass.")
print(f"Expected exponent sum = ordinary degree expectation = {ordinary}. Bound = {bound}.")
print(f"Fourier degree expectation = {fourier}. Maximum Fourier degree = {max_degree}.")
