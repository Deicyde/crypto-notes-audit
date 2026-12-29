"""Check the two margins without using floating-point approximations."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

assert Q(49,10)-Q(485,100) > Q(1,2**11) + Q(1,2**80)
assert Q(49,10)**10 < 2**23
reserve = Q(1,2**200)
spent = 2*Q(1,2**254)
assert spent/reserve == Q(1,2**53)
print("Reserve divided by the sum of the two allowances", reserve/spent)
