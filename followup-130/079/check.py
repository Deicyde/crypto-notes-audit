"""Check the two expressions for the length of a fixed-width record."""
from itertools import product
from math import comb

tested = 0
for D,k,b,d,ell,copies in product(range(1,6),range(5),range(1,5),range(1,6),range(6),range(5)):
    table = comb(k,2)*b*b*d*ell
    m = D*comb(k,2)*b*b*d+k
    assert copies*(table+(D-1)*table+k*ell) == copies*m*ell
    tested += 1
print(f"Checked {tested} combinations of field widths and multiplicities.")
