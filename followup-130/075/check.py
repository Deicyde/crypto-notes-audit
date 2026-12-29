"""Check the finite-exponent argument on a sequence with alternating exceptional masses."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

lengths = range(3, 101)
exponents = (1, 4, 10)
mass = {t: Q(t % 2, 2) for t in lengths}
good = {j: {t for t in lengths if mass[t] <= Q(1, t**j)} for j in exponents}
shared = set.intersection(*good.values())
assert shared == good[max(exponents)] == {t for t in lengths if t % 2 == 0}
print(f"Lengths 3 through 100, exponents {exponents}, {len(shared)} common good lengths, exactly the even ones.")
