"""Compare the honest error accounting using rational arithmetic."""
from fractions import Fraction as Q

for ell in range(12, 257):
    d = 0
    while 2 * 3**d < ell * 2**d:
        d += 1
    k, m = 2**d, 2**ell
    assert d >= 5 and k*k <= m
    # Use m^3 as a common lower bound on the alphabet size.
    a = (k+1) * (Q(2*(k-1), m) + Q(2*m, m**3))
    b = (k+1) * (Q(2*(k-1), m) + Q(k*m, m**3))
    target = Q(2*k*k, m)
    assert a < b <= target
    if ell == 12:
        print(f"ell = 12, k = {k}, m = {m}, bound = {target}, slack = {target-b}")
print("Checked 245 lengths with a common conservative alphabet bound.")
