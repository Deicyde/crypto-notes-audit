"""An admissible code meeting both closed endpoints of Note 205 Theorem 1.2."""
from fractions import Fraction
from itertools import product

n = 4
radius = Fraction(1, 4)
threshold = Fraction(3, 4)
code = ((0,) * n, (1,) * n)
cases = []
for x, y, i in product(code, product((0, 1), repeat=n), range(n)):
    errors = sum(a != b for a, b in zip(x, y))
    if errors <= radius * n:
        # Choose one uniformly random position j, read y[j], and return it.
        success = Fraction(sum(y[j] == x[i] for j in range(n)), n)
        cases.append((errors, success))
assert len(cases) == 40
assert min(p for _, p in cases) == threshold
assert sum(d == radius * n and p == threshold for d, p in cases) == 32
print("40 admissible (codeword, received word, target) triples")
print("8 clean triples succeed with probability 1")
print("32 triples at distance 1 succeed with probability 3/4")
