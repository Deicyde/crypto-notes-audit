"""Test the two equal error allowances and target precision."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for t in range(101):
    for m in range(50):
        runs = 2*(t+1)*(4*m+1)**2
        assert Q(runs, 2*(4*m+1)**2) == t+1
    assert 2*Q(1,2**(t+1)) == Q(1,2**t)
assert 2*3*2+4 == 16
print("5050 vote exponents and 101 combined allowances checked")
