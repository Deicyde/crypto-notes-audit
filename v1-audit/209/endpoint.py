"""Exact checks of the range-sensitive endpoint for Note 209."""
from fractions import Fraction


def degree(values):
    # x is a mask of the coordinates set to one. Undo evaluation at all
    # 0/1 points to recover the multilinear coefficients over the integers.
    a = list(values)
    bit = 1
    while bit < len(a):
        for x in range(len(a)):
            if x & bit:
                a[x] -= a[x ^ bit]
        bit *= 2
    return max((x.bit_count() for x, c in enumerate(a) if c), default=0)


def check(n):
    N = 2**n
    target = [int(x != 0) for x in range(N)]
    assert degree(target) == n
    errors = [0]*N
    restricted = [0]*N
    corrections = set()
    for z in range(N):
        p = target.copy()
        p[z] += (-1)**z.bit_count()
        assert degree(p) == (n-1 if z else 0)
        mismatches = [x for x in range(N) if target[x] != p[x]]
        assert mismatches == [z]
        errors[z] += 1
        boolean = all(y in (0, 1) for y in p)
        assert boolean == (z == 0 or z.bit_count() % 2 == 1)
        if boolean:
            restricted[z] += 1
            corrections.add(tuple(p))
    assert min(errors) == max(errors) == 1
    assert sum(restricted) == N//2 + 1
    print(f"n={n}: field outputs {Fraction(1,N)}, Boolean outputs {Fraction(1,sum(restricted))}")

    if n <= 4:
        low = 0
        one_error = set()
        for mask in range(2**N):
            table = tuple((mask >> x) & 1 for x in range(N))
            if degree(table) == n:
                continue
            low += 1
            bad = [x for x in range(N) if table[x] != target[x]]
            assert any(x == 0 or x.bit_count() % 2 for x in bad)
            if len(bad) == 1:
                one_error.add(table)
        assert one_error == corrections
        print(f"  {2**N} Boolean tables, {low} of degree below n, {len(one_error)} with one error")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in range(2, 9):
        check(n)
