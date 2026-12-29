"""Check the XOR splitting with the final share carried directly."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for size in range(11):
    for m in range(2):
        shares = {row+(m ^ (sum(row)%2),) for row in product(range(2), repeat=size)}
        assert shares == {r for r in product(range(2), repeat=size+1) if sum(r)%2 == m}
        assert len(shares) == 2**size
print("All uniform splittings matched for both messages and 1 through 11 shares")
