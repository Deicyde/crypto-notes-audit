"""Illustrate the distinction between eventual fit per finite table and uniform fit."""

from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")


# For a nonnegative k, 2^bit_length(k) is the smallest power of two strictly above k.
def capacity(k):
    return 1 << k.bit_length()


count = 0
for lines in product(range(16), repeat=4):
    # Two encoded row numbers and two column numbers, fixed before choosing k.
    m = max(lines)
    assert max(lines[:2]) < capacity(m) and max(lines[2:]) < capacity(m)
    count += 1
for k in range(257):
    # A fresh index set of size capacity(k)+1 cannot fit into this many tag values.
    assert len(range(capacity(k) + 1)) > capacity(k) > k
print("Fixed assignments:", count, "Growing index sets:", 257)
