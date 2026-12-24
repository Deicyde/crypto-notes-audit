"""A two-variable weight certificate over F_3 for the 81-element field."""
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# (i,j,c) denotes c D^i W^j. D=B-1 and W=Z-1.
terms = [
    (1, 8, 2), (3, 7, 1), (3, 8, 1), (4, 7, 1),
    (4, 8, 2), (6, 7, 1), (7, 5, 2), (7, 7, 1),
    (12, 4, 2), (13, 4, 2), (18, 0, 2), (22, 1, 2),
    (27, 1, 2), (30, 3, 1), (31, 1, 2), (31, 2, 2),
    (34, 4, 1), (34, 5, 2), (36, 0, 2), (36, 1, 2),
    (40, 0, 2), (40, 1, 2), (49, 0, 1), (49, 1, 1),
    (58, 0, 2), (58, 1, 2), (67, 0, 1), (67, 1, 1),
    (76, 0, 2), (76, 1, 2),
]
assert len({(i,j) for i,j,v in terms}) == len(terms)
cols = [(i+2*j)%80 for i,j,c in terms]
assert min(cols) >= 17
poly = {}
for i,j,c in terms:
    for a in range(i+1):
        for k in range(j+1):
            v = c*comb(i,a)*comb(j,k)*(-1)**(i-a+j-k)
            poly[a,k] = (poly.get((a,k),0)+v)%3
assert poly.pop((0,0)) == 1
rows = [(9*(2*a+k))%80 for (a,k),v in poly.items() if v]
assert min(rows) >= 17
print(f"{len(terms)} column terms, constant 1 and {len(rows)} nonconstant row terms.")
print(f"Column weight interval [{min(cols)},{max(cols)}], row weight interval [{min(rows)},{max(rows)}].")
