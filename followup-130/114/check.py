"""Check composition order and the untouched coordinate in a toy four-bit model."""
from itertools import product

values = range(16)


def layer(x):
    # Permute the lower three bits by toggling bit 2 if both lower bits are set.
    return x ^ (4 if x & 3 == 3 else 0)


def affine(x, u):
    return (((x << 1) & 15) | (x >> 3)) ^ u


assert {layer(x) for x in values} == set(values)
assert all(x >> 3 == layer(x) >> 3 for x in values)
for r in range(3):
    count = 0
    for offsets in product(values, repeat=r+1):
        outputs = set()
        for x in values:
            y = affine(x, offsets[0])
            for u in offsets[1:]:
                y = affine(layer(y), u)
            outputs.add(y)
        assert outputs == set(values)
        count += 1
    print(f"r = {r}, {count} bijections checked on every input")
