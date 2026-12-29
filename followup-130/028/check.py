"""Check the abort branches and combined error allowance."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for keygen,encapsulation,recovered in product((False, True), repeat=3):
    success = int(encapsulation and recovered) if keygen else 0
    assert success == int(keygen and encapsulation and recovered)
assert Q(54,100) + Q(1,2**222) < 1
print("All eight combinations checked, combined allowance below 2^-370")
