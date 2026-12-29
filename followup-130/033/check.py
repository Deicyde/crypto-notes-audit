"""Bound the total error from two conditional probabilities."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for i,j in product(range(101), repeat=2):
    p,e = Q(i,100), Q(j,100)
    assert p+(1-p)*e <= p+e
assert Q(1,4)+Q(3,4)*Q(1,4) == Q(7,16)
print("Checked 10201 pairs of error probabilities including the 7/16 example")
