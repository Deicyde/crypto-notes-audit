"""Check coordinate dependence on all inputs and both coin values."""
from itertools import product


def encode(z, r):
    return r, z[r], z[1 - r]


def decode(word):
    r, x, y = word
    return (x, y) if r == 0 else (y, x)


def depends(j, r):
    return {i for i in range(2) for z in product(range(2), repeat=2)
            if encode(z, r)[j] != encode((z[0] ^ (i == 0), z[1] ^ (i == 1)), r)[j]}


for x, y, r in product(range(2), repeat=3):
    z = (x, y)
    assert decode(encode(z, r)) == z
    assert encode(z, r)[1] == x ^ (r & (x ^ y))
    assert encode(z, r)[2] == y ^ (r & (x ^ y))
for j in range(3):
    fixed = [depends(j, r) for r in range(2)]
    combined = set.union(*fixed)
    assert max(map(len, fixed)) <= 1
    assert combined == ({0, 1} if j else set())
    print(f"Position {j}, supports at coins 0 and 1 = {list(map(sorted, fixed))}, union = {sorted(combined)}")
