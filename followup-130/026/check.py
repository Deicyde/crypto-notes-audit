"""Check the abort and inconsistency allowances as rational numbers."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

extra = Q(1,2**219)
assert Q(3,2**221) + Q(1,2**256) < extra
abort = Q(19,5000)**8 + Q(1,2**70) + extra
assert abort*2**64 < Q(818,1000)
assert (abort+extra)*2**64 < 1
print("Joint abort uses less than 81.8 percent of its allowance")
print("Joint abort plus inconsistency is below 2^-64")
