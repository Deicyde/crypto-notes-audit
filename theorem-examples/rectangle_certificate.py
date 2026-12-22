"""Exhaustive 4-bit witness for the rectangle predicates in note 143.

Only Python's standard library is needed. Bits in a mask indicate coordinates
owned by Red. All local assignments are padded with zeros in the other bits.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product

BITS = 4
FULL = (1 << BITS) - 1
POINTS = range(FULL + 1)
ONES = {0, 2, 4, 5}
MIN_SIDE = 2  # 2**(epsilon*n) for epsilon = 1/4
BAD_LIMIT = Fraction(1, 4)  # 2**(-sqrt(n))


def rectangle(a, b):
    return frozenset(x ^ y for x, y in product(a, b))


def check_cover():
    red = 3
    big = [
        ((1, 3), (0, 8)), ((1, 3), (0, 12)),
        ((2, 3), (4, 8)), ((2, 3), (4, 12)),
        ((0, 1), (8, 12)), ((0, 2), (8, 12)),
    ]
    law = [(a, b, Fraction(1, 8)) for a, b in big]
    law += [((x & red,), (x & (FULL ^ red),), Fraction(1, 16)) for x in ONES]
    mass = [Fraction(0) for _ in POINTS]
    bad = Fraction(0)
    assert sum(p for _, _, p in law) == 1
    for a, b, p in law:
        assert all(x & red == x for x in a)
        assert all(y & red == 0 for y in b)
        cells = rectangle(a, b)
        assert len(cells) == len(a) * len(b)
        assert len({x in ONES for x in cells}) == 1
        if min(len(a), len(b)) < MIN_SIDE:
            bad += p
        for x in cells:
            mass[x] += p / len(cells)
    assert set(mass) == {Fraction(1, 16)}
    assert bad == BAD_LIMIT
    print(f"Weighted cover: each point has mass {mass[0]}, small rectangles have mass {bad}.")


def big_sides(mask):
    local = [x for x in POINTS if x & mask == x]
    return [s for k in range(MIN_SIDE, len(local) + 1) for s in combinations(local, k)]


def best_disjoint(red):
    candidates = []
    for a, b in product(big_sides(red), big_sides(FULL ^ red)):
        r = rectangle(a, b)
        if len({x in ONES for x in r}) == 1:
            candidates.append(r)

    @lru_cache(None)
    def maximum(free):
        # Choose any first rectangle. Every other selected one must avoid it.
        return max((len(r) + maximum(free - r) for r in candidates if r <= free), default=0)

    return maximum(frozenset(POINTS))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    check_cover()
    scores = [best_disjoint(red) for red in POINTS]
    print("Maximum disjoint large coverage by Red mask 0–15:", scores)
    required = (1 - BAD_LIMIT) * len(POINTS)
    assert max(scores) == 10 < required == 12
    print(f"Disjoint maximum {max(scores)}/{len(POINTS)}, required {required}/{len(POINTS)}.")
