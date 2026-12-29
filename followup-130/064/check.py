from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Use Python without -O")

examples = list(product((0, 1), repeat=4))
shared = sum(a and (x or y) for a, b, x, y in examples)
fresh = sum((a and x) or (b and y) for a, b, x, y in examples)
assert (shared, fresh) == (6, 7)
print("Two fair tests and two fair votes:", shared, fresh, "of", len(examples))
grid = [F(i, 16) for i in range(17)]
for p, d in product(grid, repeat=2):
    for j in range(1, 33):
        shared = p * (1 - (1-d)**j)
        fresh = 1 - (1-p*d)**j
        assert shared <= fresh <= j*p*d
        if j == 2:
            assert fresh - shared == p*(1-p)*d*d
print("Checked 289 parameter pairs at 32 lengths")
