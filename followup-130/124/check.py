"""Exact total variation and two observable errors for laws in multiples of 1/32."""

from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O")
N = 32
count = joint = 0
for a, b, c in combinations(range(N + 3), 3):
    aa, ab, ba, bb = a, b - a - 1, c - b - 1, N + 2 - c
    assert min(aa, ab, ba, bb) >= 0 and aa + ab + ba + bb == N
    twice_tv = abs(aa - N // 2) + ab + ba + abs(bb - N // 2)
    mean = abs(aa + ab - ba - bb)
    differ = 2 * (ab + ba)
    assert max(mean, differ) <= twice_tv
    joint += 0 < twice_tv == mean == differ
    count += 1
print(count, "laws checked. Positive distance with both inequalities tight:", joint)
