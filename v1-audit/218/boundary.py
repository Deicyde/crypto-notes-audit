"""Exhaust failing small families of hyperplanes over F2 and F3."""
from itertools import product, combinations
from math import comb


def rows(p, n):
    vertices = list(product((0, 1), repeat=n))
    for a in product(range(p), repeat=n):
        if next((x for x in a if x), None) != 1:
            continue  # exactly one representative per nonzero normal direction
        supports = sum((c != 0) << i for i, c in enumerate(a))
        hits = [0] * p
        for y, point in enumerate(vertices):
            rhs = sum(c * x for c, x in zip(a, point)) % p
            hits[rhs] |= 1 << y
        for hit in hits:
            yield hit, supports


def union(values):
    result = 0
    for v in values:
        result |= v
    return result


def check(p, n):
    # Any minimal obstruction to either claim in dimension n has
    # <= ceil(n/2) equations. Test both predicates on each covering family.
    planes = list(rows(p, n))
    assert len(planes) == p*(p**n-1)//(p-1)
    all_points = (1 << (2**n))-1
    all_axes = (1 << n)-1
    total = sum(comb(len(planes), k) for k in range(1, (n+1)//2+1))
    small, failing = set(), set()
    for k in range(1, (n+1)//2+1):
        for family in combinations(range(len(planes)), k):
            hit = 0
            for i in family:
                hit |= planes[i][0]
            if hit != all_points:
                continue
            if any(union(planes[j][0] for j in family if j != i) == all_points for i in family):
                continue  # minimal by inclusion is enough for both tests
            supports = tuple(planes[i][1] for i in family)
            if union(supports) == all_axes:
                small.add(family)
            if all(union(part).bit_count() >= 2*s-1
                   for s in range(1, k+1) for part in combinations(supports, s)):
                failing.add(family)
    print(f"F{p} n={n} families={total} essential below real bound={len(small)} "
          f"minimal failures of count test={len(failing)}")
    assert small == failing
    if small:
        # Consecutive blocks of p rows correspond to each normalized normal.
        parallel = sum(len({i//p for i in fam}) == 1 for fam in small)
        assert all(n == 2*len(fam)-1 for fam in small)
        for fam in small:
            for k in range(1, len(fam)):
                for part in combinations(fam, k):
                    assert union(planes[i][1] for i in part).bit_count() >= 2*k
        print(f"  First failure: {parallel} parallel families, {len(small)-parallel} others. n = 2m - 1.")
        print("  Only the full family is tight in every case.")
    if n < 2*p-1:
        assert not small
    else:
        assert small  # at least the explicit residue layers
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    total = sum(check(p, n) for p in (2, 3) for n in range(1, 2*p))
    print(f"{total} families checked")
