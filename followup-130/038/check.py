"""Check the reported accuracy after relaxing the numerical allowance."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for z in range(1, 1025):
    for z_prime in [3*z, 3*z+1, 4*z]:
        assert Q(1,z_prime) <= Q(1,3*z) <= Q(1,z)
print("3072 comparisons including equality at the factor-three threshold")
