"""Find where the aggregate correctness bound first beats one."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for n in range(1, 513):
    bound = Q(3*n+1, 2**n)
    assert (bound < 1) == (n >= 4)
    assert Q(3*n+4, 2**(n+1)) < bound
print("First strict improvement at N = 4, decreasing through 512")
