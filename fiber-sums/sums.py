"""Verify the four punctured-line identities in Sum.md over F_2."""
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# (i,j) denotes D^i W^j. Each listed monomial has coefficient one.
certificates = {
    2: [(0,9), (1,8), (4,7), (8,8), (8,9), (9,4), (12,3), (16,8),
        (16,9), (17,0), (20,1), (24,0), (24,8), (24,9), (28,1),
        (32,0), (36,0), (40,0), (44,0), (48,0), (52,0), (56,0), (60,0)],
    4: [(0,9), (1,8), (4,7), (16,8), (16,9), (17,0), (20,1),
        (32,0), (36,0), (48,0), (52,0)],
    8: [(1,8), (32,0), (32,8)],
    16: [(0,9)],
}
assert set(certificates) == {2,4,8,16}
for alpha, terms in certificates.items():
    assert len(terms) == len(set(terms))
    columns = [(i+2*j)%63 for i,j in terms]
    assert min(columns) > 16
    # Multiply out (1+B)^i (1+Z)^j as a formal polynomial.
    row = set()
    for i,j in terms:
        product = {(0,0)}
        for delta in [(1,0)]*i+[(0,1)]*j:
            shifted = {(a+delta[0],k+delta[1]) for a,k in product}
            product ^= shifted
        row ^= product
    assert (0,0) in row
    row.remove((0,0))
    weights = [(8*(2*a+k)+alpha)%63 for a,k in row]
    assert min(weights) > 16
    print(f"alpha={alpha}: {len(terms)} column terms, constant 1 and {len(row)} other row terms.")
    print(f"  Column weights [{min(columns)},{max(columns)}], shifted row weights [{min(weights)},{max(weights)}].")

for i in range(2,17):
    assert any(alpha<=i and comb(i,alpha)%2 for alpha in certificates)
print("Every exponent from 2 through 16 is detected by a translated coefficient.")
