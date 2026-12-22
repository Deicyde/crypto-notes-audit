"""Finite cross-check of note 204's lowInfluence formula using exact rational arithmetic.

This is independent Python code, not an execution or replay of the Lean library.
Bit masks represent words and subsets. The test function is 1 on every word.
"""

from collections import Counter
from fractions import Fraction


def subspaces(n):
    found = {frozenset({0})}
    queue = list(found)
    while queue:
        v = queue.pop()
        yield v
        for x in range(1 << n):
            if x in v:
                continue
            larger = v | frozenset(y ^ x for y in v)
            if larger not in found:
                found.add(larger)
                queue.append(larger)


def character(mask, word):
    return (-1) ** ((mask & word).bit_count())


def coefficient(v, mask):
    return Fraction(sum(character(mask, w) for w in v), len(v))


def dual_distance(n, v):
    return min(
        (a.bit_count() for a in range(1, 1 << n) if coefficient(v, a) == 1),
        default=float("inf"),
    )


def low_influence(n, v, d, z):
    return sum(
        coefficient(v, a) ** 2
        for a in range(1 << n)
        if a & (1 << z) and a.bit_count() <= d
    )


def main():
    n = 4
    v = frozenset({0, 15})
    assert dual_distance(n, v) == 2
    values = [low_influence(n, v, 2, z) for z in range(n)]
    assert values == [3] * n
    print("Repetition code, constant function 1, d=2, values", [int(x) for x in values])
    spaces = list(subspaces(n))
    assert len(spaces) == 67
    for d in (1, 2, 3, 4):
        counts = Counter()
        for v in spaces:
            guarded = dual_distance(n, v) > 2 * d
            nonzero = any(low_influence(n, v, d, z) > 0 for z in range(n))
            counts[guarded, nonzero] += 1
        assert counts[True, True] == 0
        print(
            f"d={d} | total {len(spaces)} | pass guard {counts[True, False]} | "
            f"nonzero among those passing {counts[True, True]} | "
            f"nonzero among those failing {counts[False, True]}"
        )


if __name__ == "__main__":
    main()
