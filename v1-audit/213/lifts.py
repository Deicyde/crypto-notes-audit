"""Exhaust the reduced-basis types for q=9 on two coordinates.

This script has no dependency on Lean. The finite samples of lifts test the
coefficient identity separately from the enumeration of all direction counts.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb

DIRECTIONS = ((1, 0), (0, 1), (1, 1), (1, 2))


def compositions(total, k):
    if k == 1:
        yield (total,)
    else:
        for a in range(total + 1):
            for tail in compositions(total - a, k - 1):
                yield (a,) + tail


def coefficient(c):
    # [x^8 y^8] x^a y^b (x+y)^s (x+2y)^t.
    a, b, s, t = c
    assert sum(c) == 16
    return sum(comb(s, i)*comb(t, j)*2**j
               for i in range(s+1) if 0 <= (j := 8-b-i) <= t) % 3


def group_product(vectors):
    # Integer signed counts with each occurrence used zero or one time.
    counts = [0]*81
    counts[0] = 1
    for a, b in vectors:
        new = [-c for c in counts]
        for j, c in enumerate(counts):
            x, y = divmod(j, 9)
            new[9*((x+a) % 9) + (y+b) % 9] += c
        counts = new
    return tuple(c % 3 for c in counts)


def sample_lifts(c):
    vectors = [v for v, k in zip(DIRECTIONS, c) for _ in range(k)]
    yield vectors, 1
    for h in range(3):
        shifted = []
        scalar = 1
        for j, (a, b) in enumerate(vectors):
            s = 1 + int((j+h) % 3 == 0)
            scalar = scalar*s % 3
            shifted.append(((s*a+3*(j+h)) % 9, (s*b+3*(j//3+h)) % 9))
        yield shifted, scalar


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    candidates = list(compositions(16, 4))
    good = []
    checked = 0
    for c in candidates:
        top = coefficient(c)
        if top:
            good.append(c)
        for vectors, scalar in sample_lifts(c):
            assert group_product(vectors) == (scalar*top % 3,)*81
            checked += 1
    print(f"{len(candidates)} submultiset count vectors, {len(good)} with nonzero top coefficient")
    print(f"{checked} sample products, {81*checked} individual coefficient comparisons")

    # A basis modulo 3 uses two different directions. Orders, nonzero
    # column scalings and the lifts do not affect the viable count vectors.
    types = tuple(combinations(range(4), 2))
    pools = Counter()
    for bases in combinations_with_replacement(types, 16):
        counts = Counter(i for pair in bases for i in pair)
        pools[tuple(counts[i] for i in range(4))] += 1
    assert sum(pools.values()) == comb(21, 5)
    assert set(pools) == {v for v in compositions(32, 4) if max(v) <= 16}
    choices = {}
    for v in pools:
        choices[v] = sum(all(x <= y for x, y in zip(c, v)) for c in good)
        assert choices[v] > 0
    mixed = [v for v in pools if sorted(v)[-2] < 8]
    print(f"{sum(pools.values())} multisets of reduced basis types, {len(pools)} distinct pools")
    print(f"Every pool has a certificate. Minimum choices {min(choices.values())}, maximum {max(choices.values())}")
    print(f"{len(mixed)} pools lack two directions of multiplicity at least eight")
    v = (16, 6, 5, 5)
    pick = next(c for c in good if all(x <= y for x, y in zip(c, v)))
    print(f"Example pool {v}, selection {pick}, coefficient {coefficient(pick)} modulo 3")


if __name__ == "__main__":
    main()
