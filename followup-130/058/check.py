"""Verify the sizes of bit-string sets and two possible coordinate orders."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for f in range(11):
    assert len(set(product((0,1), repeat=f))) == 2**f
pairs = set(product((0,1), repeat=2))
assert {pair[::-1] for pair in pairs} == pairs
assert sum(pair != pair[::-1] for pair in pairs) == 2
print("Lengths 0 through 10 checked, coordinate swap moves two strings at length 2")
