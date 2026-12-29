"""Check the one-trial ceiling and the vote margin."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for h in range(1,1025):
    assert Q(2*h+1,16*h) <= Q(3,16)
# exp(3/4) exceeds two by its quadratic Taylor lower bound.
x = Q(3,4)
assert 1+x+x*x/2 > 2 and x/4 < 2*Q(5,16)**2
print("One-trial bound checked through 1024, vote exponent strictly sufficient")
