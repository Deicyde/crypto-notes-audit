"""Compare the repetition counts with the majority-vote exponent."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for rounds in range(1, 101):
    m = rounds-1
    q = 16*m+4
    for parameter in range(1, 101):
        runs = 8*parameter*(4*rounds-3)**2
        assert Q(2*runs, q*q) == parameter
        assert parameter*q*q+1 == 2*runs+1
print("10000 repetition counts and exponents checked")
