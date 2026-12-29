"""Compare odd overlap with the union bound for fixed-weight subsets."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

from math import comb

cases = 0
for k in range(1, 25):
    n = 2 * k
    for t in range(n + 1):
        # Fix the first subset. Count second subsets according to intersection size.
        counts = [comb(t, i) * comb(n - t, t - i) for i in range(t + 1)]
        assert sum(counts) == comb(n, t)
        error = Q(sum(counts[1::2]), sum(counts))
        assert error <= Q(t*t, n)
        if k == 4 and t == 2:
            assert error == Q(3, 7)
            print(f"k=4, t=2, odd intersection probability {error}, bound 1/2")
        cases += 1
print(f"Checked {cases} pairs of k and t, including empty and full subsets.")
