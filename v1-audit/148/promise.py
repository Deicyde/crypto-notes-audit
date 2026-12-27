"""Exact arithmetic for the two threshold checks in the Note 148 review."""
from fractions import Fraction as Q
from math import factorial


def audit(k):
    n = 2**k
    published = Q(99, 100) / 20 - Q(1, 100) - Q(10000, n)
    # For x>=0, exp(-x) <= 1/(sum_{i=0}^5 x^i/i!).
    def upper(x):
        return 1 / sum(x**i / factorial(i) for i in range(6))

    gradient = 2 * 8
    proxy = gradient**2 + 2
    yes = upper(Q(n) * (Q(62, 100) - Q(3, 5))**2 / (2 * proxy))
    no = 2 * upper(Q(n) * Q(1, 100)**2 / 2)
    return published, yes + no


for k in (20, 21, 22, 24):
    gap, correction = audit(k)
    print(f"k = {k}: upstream lower bound {float(gap):.9f}, "
          f"conditioning upper bound {float(correction):.9f}")

assert audit(20)[0] < Q(3, 100) < audit(21)[0]
assert audit(20)[1] > Q(1, 5) > audit(21)[1]
# A two-sided pointwise solver has conditional acceptance gap at least 1/3.
assert Q(1, 3) - Q(1, 5) == Q(2, 15)
# t=floor(log2 s)+5, so 2s/p^t < 2*2/2^5 for every prime p.
assert Q(2, 15) - Q(4, 2**5) == Q(1, 120)
print("Exact rational tests passed. Displayed decimals are rounded.")
