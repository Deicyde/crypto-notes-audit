from fractions import Fraction as F
from itertools import product
from math import prod

if not __debug__:
    raise SystemExit("Use Python without -O")

# A term of value 1 forces the corresponding label to equal 1.
pairs = [(0, 0), (0, 1), (1, 1)]
count = 0
for length in range(9):
    for data in product(pairs, repeat=length):
        for bit in (0, 1):
            decoded = prod(1 ^ ((label ^ bit) & term) for term, label in data)
            assert decoded == (bit if any(t for t, _ in data) else 1)
            count += 1
print(f"Verified {count} product cases including empty products")
assert F(7, 8)**8 < F(1, 2)
for s in range(1, 65):
    M = 2**s
    k = 2*s + 2
    assert M * F(7, 8)**(8*k) < F(M, 2**k) == F(1, 4*M)
    assert F(3, 4)**(8*s) < F(1, 8**s)
    for m in range(5):
        N = 2**m
        p = 1 - F(1, 8*N)
        assert p**(8*N) < F(1, 2)
        assert M * p**(24*N*s) < F(1, 4**s)
print("Compared schedules for s=1..64 and N=1,2,4,8,16")
