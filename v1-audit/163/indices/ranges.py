"""Integer checks for the printed numbering in Appendix B.1 of Note 163."""
from collections import defaultdict


def direct(base, limit):
    # Use the first power strictly above 6m, as in the paper.
    power, j = 1, 0
    failures = defaultdict(list)
    for la in range(1, limit + 1):
        m = 1 << la
        while power <= 6 * m:
            power *= base
            j += 1
        largest = power + 6 * m
        assert power <= largest < 2 * power <= base * power
        if largest > 19 * m:
            failures[j].append(la)
    return failures


def intervals(base, limit):
    # For each exponent j, independently solve B^(j-1) <= 6m and 13m < B^j.
    lower, j = 1, 1
    failures = {}
    ternary = []
    while lower <= 6 << limit:
        upper = lower * base
        first = max(1, ((lower - 1) // 6).bit_length())
        last = ((upper - 1) // 13).bit_length() - 1
        if lower > 6:
            m = 1 << first
            assert 3 * m < lower <= 6 * m
            if base == 2:
                assert last < first
            if base == 3:
                ternary.append(first <= last)
                if len(ternary) >= 3:
                    assert any(ternary[-3:])
            if base == 4:
                assert upper == 16 * m and first == last
            if base >= 5:
                assert first <= last
            if base == 10:
                assert last - first + 1 in (2, 3)
                assert (last == first + 2) == (52 * m < upper)
        if first <= last:
            failures[j] = list(range(first, min(limit, last) + 1))
        lower, j = upper, j + 1
    return failures


def small_formula(base, la):
    # Use z_0 repeated in every source slot. Both signs of y_* occur in each pair.
    m, power = 1 << la, 1
    while power <= 6 * m:
        power *= base

    def copy(i, g, p):
        return power + 6 * i + 3 * g + p

    rows = [tuple(copy(0, 1, p) for p in range(3))] * m
    rows.extend((-copy(i, 0, p), -copy(i, 1, q), sign * (power + 6 * m))
                for i in range(m) for p in range(3) for q in range(3) for sign in (1, -1))
    names = {abs(x) for row in rows for x in row}
    assert all(len(set(map(abs, row))) == 3 for row in rows)
    assert names == set(range(power, power + 6 * m + 1))
    assert len(rows) == 19 * m
    return max(names), len(rows)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    limit = 4096
    for base in range(2, 65):
        hits = direct(base, limit)
        assert hits == intervals(base, limit)
        assert bool(hits) == (base != 2)
        for la in range(1, 9):
            top, count = small_formula(base, la)
            assert (top > count) == any(la in group for group in hits.values())
        if base in (2, 3, 4, 5, 10):
            first = [x for group in list(hits.values())[:6] for x in group][:6]
            print(f"base {base}: {sum(map(len, hits.values()))} failures, first lambdas {first}")
    print("Direct scan and closed interval counts agree for bases 2..64, lambda 1..4096.")
    print("Constructed all 504 small formulas for bases 2..64, lambda 1..8.")
    for la in range(1, 9):
        top, count = small_formula(10, la)
        print(f"decimal lambda {la}: largest {top}, clauses {count}, fits {top <= count}")
    print("First three-size decimal group:", next((j, xs) for j, xs in direct(10, limit).items()
                                                   if len(xs) == 3))
    assert small_formula(26, 1) == (38, 38)
    print("Equality control: base 26, lambda 1, largest 38, clauses 38.")
