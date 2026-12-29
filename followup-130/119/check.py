"""Check the finite bound without floating point or rounded logarithms."""
from math import comb

n, d = 100, 2
width = comb(n, n // 2)
assert n < 2**7
assert d <= n - 2 * 7 - 4
assert width >= 2 * (10**28 + 7)
print(f"100 choose 50 = {width}")

# At errors 1/4 and 1/4, the penalty is 2 log2(4) + 8 = 12.
# Solve B + 12 < (2^100 / 120)^(1/3) / 2 with integers only.
def below_bound(b):
    return 120 * (2 * (b + 12))**3 < 2**n


lo, hi = 0, 2**n
assert below_bound(lo) and not below_bound(hi)
while hi - lo > 1:
    mid = (hi + lo) // 2
    if below_bound(mid):
        lo = mid
    else:
        hi = mid
assert lo == 1_097_091_304 and not below_bound(lo + 1)
print(f"Largest integer strictly below the real bound = {lo}")
