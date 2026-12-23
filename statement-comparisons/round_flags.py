"""Standalone check for the lifetime cutoff in note 209, Section 5."""

if not __debug__:
    raise RuntimeError("Run this check without Python optimization.")

from fractions import Fraction
from itertools import product
from math import factorial

m = 20
kappa = 1
theta = Fraction(1, 2**24)


def status(lives, j):
    """Use the monomials of 1 + sum x_i restricted to survivors T_j."""
    monomials = [()] + [(i,) for i, life in enumerate(lives) if life >= j]
    candidates = []
    for S in monomials:
        # At c=1 the expression is at most |S|. Larger c than
        # |S|+1 cannot decrease the minimum when kappa >= 1.
        r = min(sum(lives[i] >= j + c for i in S) + kappa * (c - 1)
                for c in range(1, len(S) + 2))
        candidates.append((len(S) + r, r > len(S) - kappa))
    # Ties count as good when at least one maximizer qualifies.
    return max(candidates)


assert 20 * 1 <= kappa * m
assert status((21,), m) == (2, True)
assert status((20,), m) == (1, False)
print("Round 20 (best score, good) for 1+x")
print("Lifetime 21:", status((21,), m))
print("Lifetime 20:", status((20,), m))

# A lifetime >= 21 behaves exactly like 21 for these linear monomials.
# Exhaust the classes 0 to 20 and >= 21 for two variables.
count = 0
for lives in product(range(m + 2), repeat=2):
    capped = tuple(min(m, t) for t in lives)
    for j in range(1, m + 1):
        assert [t >= j for t in lives] == [t >= j for t in capped]
        diff = status(lives, j)[1] != status(capped, j)[1]
        assert diff == (j == m and max(lives) > m)
        count += 1
    for sample in (lives, capped):
        assert sum(status(sample, j)[1] for j in range(1, m + 1)) >= 18
print("Two-variable round comparisons:", count)

# Under independence the difference has probability 1-(1-p)^n.
# Use 1-p <= exp(-p) and a rational lower bound on exp(n*p).
p = theta ** (m + 1)
n = 2**508
assert p == Fraction(1, 2**504)
assert n * p == 16
lower_exp = sum((n * p)**i / factorial(i) for i in range(33))
assert 1 - 1 / lower_exp > Fraction(9999998, 10000000)
print("One-variable probability of different final flags: 2^-504")
print("At 2^508 variables the probability exceeds 99.99998%.")
