"""Check the exact boundary of strict majority for a bit by counting all vote words."""

from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")
total = 0
for n in range(17):
    strict = tied = 0
    for bits in product([0, 1], repeat=n):
        ones = sum(bits)
        for intended in [0, 1]:
            errors = n - ones if intended else ones
            if 2 * errors < n:
                assert (2 * ones > n) == intended
                strict += 1
            elif 2 * errors == n:
                tied += 1
    assert tied == (0 if n % 2 else 2 * comb(n, n // 2))
    assert strict * 2 + tied == 2 ** (n + 1)
    total += 2 ** (n + 1)
    if n in (0, 1, 2, 3, 4, 15, 16):
        print(f"copies={n} strict={strict} tied={tied}")
print("Vote words paired with intended bits:", total)
