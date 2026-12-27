"""Small check of the exact constant-guess probability and the leaf argument."""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb

# Field elements written as a + b*t with t^2 = t + 1, encoded as a + 2b.
def mul(x, y):
    a, b = x & 1, x >> 1
    c, d = y & 1, y >> 1
    return ((a*c) ^ (b*d)) | (((a*d) ^ (b*c) ^ (b*d)) << 1)


def check(i, j):
    code = (0, i, j, i ^ j)

    def first(x):
        return code.index(x) & 1

    masks = set()
    for y in range(1, 4):
        mask = first(mul(i, y)) + 2*first(mul(j, y))
        for a, x in enumerate(code):
            assert (mask & a).bit_count() % 2 == first(mul(x, y))
        masks.add(mask)
    assert masks == {1, 2, 3}

    outputs = []
    for x in range(1 << 10):
        p = 1
        for shift in range(0, 10, 2):
            p = mul(p, code[(x >> shift) & 3])
        outputs.append(first(p))
    success = Fraction(outputs.count(0), len(outputs))
    assert success == 1 - Fraction(1, 2) * Fraction(3, 4)**4

    # Every nonempty leaf of any adaptive tree of depth <= 4 is one such
    # restriction. Repeated queries can only reduce its number of fixed bits.
    tested = ties = 0
    for k in range(5):
        for positions in combinations(range(10), k):
            mask = sum(1 << p for p in positions)
            margin = {}
            for x, b in enumerate(outputs):
                margin[x & mask] = margin.get(x & mask, 0) + 1 - 2*b
            assert len(margin) == 2**k and min(margin.values()) >= 0
            tested += len(margin)
            ties += sum(m == 0 for m in margin.values())
    assert tested == sum(comb(10, k) * 2**k for k in range(5))
    print(f"basis {(i, j)}: success {success}, {tested} restrictions, {ties} ties")
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    total = sum(check(*basis) for basis in permutations((1, 2, 3), 2))
    print(f"{total} restrictions checked, no strict majority for one")
