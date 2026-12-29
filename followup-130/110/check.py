"""Verify the half-order convention on all one-bit unary functions."""
from itertools import product

functions = list(product(range(2), repeat=2))
count = 0
for r in range(6):
    for fs in product(functions, repeat=r):
        for x,y in product(range(2),repeat=2):
            a,b = x,y
            for j,f in enumerate(fs):
                if j%2 == 0:
                    a ^= f[b]
                else:
                    b ^= f[a]
                x,y = y,x ^ f[y]
            assert (x,y) == ((a,b) if r%2 == 0 else (b,a))
            count += 1
print(f"Matched both half-order conventions for {count} cases through five rounds.")
