"""Bound the natural logarithm of two by a rational series and geometric tail."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

lower = 2*(Q(1,3) + Q(1,3**3*3))
upper = lower + 2*Q(1,3**5*5)/(1-Q(1,9))
assert Q(69,100) < lower < upper < Q(7,10)
assert 27 < lower*40 < upper*40 < 28
n = 256
length = n**3+n**2+1-n
assert 2*length+1 == 33684995
print("Least sufficient integral repetition parameter 28")
print("Messages", 2*length+1)
