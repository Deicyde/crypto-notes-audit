"""Check two margins for one common batch failure rate."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

f = Q(11,5000)
assert (f**8 + Q(1,2**70) + Q(1,2**219))*2**64 < Q(26,1000)
upper = Q(8*4011*10**8 + 834 + 771,8)/(1-f)
assert upper < 401984365806 < 402*10**9
print("Mean byte upper bound rounded up", -(-upper.numerator//upper.denominator))
print("Joint abort uses less than 2.6 percent of its allowance")
