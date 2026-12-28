"""Exact checks for Constants.md. Run with python3 constants.py (no -O)."""
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise SystemExit("Enable assertions")


def lower_exp(z):
    # Odd Taylor truncation leaves a nonnegative remainder for every real z.
    return sum(z**i / factorial(i) for i in range(24))


# Published growth, Jensen, fixing, floors, and the two final branches.
assert F(17, 4)**2 > 18
assert 9*F(256, 255**2) + F(17, 4)*F(16,225) < F(34,100)
assert lower_exp(-F(34,90)) > F(2,3)
assert F(3,2)+F(1,4) < F(18,10)
assert 2**3 < 3**2 and 3**200 < 2**317 and F(317,200) < F(8,5)
assert lower_exp(F(7,10)) > 2
assert 4*F(7,10)*(1+F(4,3)) < 8
assert F(5,2)**7 < 3**6
assert 20*F(16,5)*(24+27) == 3264 < 3300
assert 7*27 == 189 < 3300
assert 960*F(317,200)+54 < 1576
print("Growth loss < 0.34 and exp(-0.34/0.9) > 2/3 verified.")
print("Fixing, floor bounds and m <= 0 exponent verified.")
print("Original denominators 3264 and 189 both < 3300.")
print("960 log2(3) + 54 < 960(317/200) + 54 =", 960*F(317,200)+54, "< 1576.")
