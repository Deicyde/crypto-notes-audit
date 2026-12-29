"""Test the image and multiplicities of the repeated-index rule in Proposition 7.4."""

from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")
count = 0
for m in range(8):
    full = set(range(m))
    sets = [{i for i, b in enumerate(bits) if b} for bits in product([0, 1], repeat=m)]
    for A, B in product(sets, repeat=2):
        if A | B == full:
            continue
        for j in full - (A | B):
            idx = [j if i in B else i for i in range(m)]
            assert set(idx) == full - B and idx.count(j) == len(B) + 1
            assert m > 0 and idx[j] == j
            count += 1
print(
    "Tested",
    count,
    "admissible set pairs with a chosen remaining position through seven candidates.",
)
