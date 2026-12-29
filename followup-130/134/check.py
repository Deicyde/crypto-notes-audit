"""Check the numerical agreement ceilings, including length zero."""
from fractions import Fraction as Q

for n in range(257):
    printed = 1 - Q(1, 2**n)
    formal = 1 - Q(1, 2**(n+10))
    assert printed < formal
    assert 1 - printed == 1024*(1 - formal)
    assert formal >= Q(1023, 1024) > Q(999,1000)
    if n >= 2:
        assert printed >= Q(1, n)
print("Matched the ratio of the two complementary probabilities at 257 lengths.")
