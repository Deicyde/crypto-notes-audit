"""Exact support and vertex profile enumeration for small real cubes."""
from itertools import combinations, combinations_with_replacement, product
from math import gcd, prod
from functools import reduce
from operator import or_


def eliminate(v, rows):
    """Reduce against a sorted integer echelon basis without division."""
    for col, row in rows:
        if v[col]:
            v = tuple(row[col] * a - v[col] * b for a, b in zip(v, row))
            g = gcd(*v)
            if g > 1:
                v = tuple(a // g for a in v)
    return v


def profiles(n):
    vertices = [v + (1,) for v in product(range(2), repeat=n)]
    axes = [tuple(int(j == i) for j in range(n + 1)) for i in range(n)]
    tests = vertices + axes
    found = set()
    for k in range(1, n + 1):
        for basis in combinations(tests, k):
            rows = []
            for v in basis:
                w = eliminate(v, rows)
                if not any(w):
                    break
                col = next(i for i, a in enumerate(w) if a)
                rows.append((col, w))
                rows.sort()
            else:
                hit = sum(1 << j for j, v in enumerate(vertices) if not any(eliminate(v, rows)))
                support = sum(1 << j for j, axis in enumerate(axes) if any(eliminate(axis, rows)))
                if hit and support:
                    found.add((hit, support))
    return sorted(found)


def submasks(mask):
    while mask:
        yield mask
        mask = (mask - 1) & mask


def union(masks):
    return reduce(or_, masks, 0)


def all_optimal_profiles(n):
    m = (n + 1) // 2 + 1
    rows = profiles(n)
    full = (1 << (1 << n)) - 1
    hits = [[i for i, (face, _) in enumerate(rows) if (face >> j) & 1] for j in range(1 << n)]
    found = set()

    def extend(chosen, covered):
        if len(chosen) == m:
            if covered == full and union(rows[i][1] for i in chosen) == (1 << n) - 1:
                found.add(tuple(sorted(chosen)))
            return
        remaining = full ^ covered
        if not remaining or remaining.bit_count() > (m - len(chosen)) * (1 << (n - 1)):
            return
        first = (remaining & -remaining).bit_length() - 1
        for i in hits[first]:
            # Every earlier row must retain at least one private vertex.
            if all(rows[j][0] & ~(rows[i][0] | union(rows[k][0] for k in chosen if k != j))
                   for j in chosen):
                extend(chosen + (i,), covered | rows[i][0])

    extend((), 0)
    assert found
    whole = (1 << m) - 1
    worst = n
    for cover in sorted(found):
        support = [union(rows[cover[j]][1] for j in range(m) if (d >> j) & 1)
                   for d in range(whole + 1)]
        for d in range(whole):
            width = support[d].bit_count()
            assert width + 2 * (m - d.bit_count()) >= n + 2
            assert any((support[j] & ~support[d]).bit_count() + 2 <= 2 * j.bit_count()
                       for j in submasks(whole ^ d))
            if d:
                worst = min(worst, width - 2 * d.bit_count())
    fullrows = [sum(rows[i][1] == (1 << n) - 1 for i in cover) for cover in found]
    if n % 2 == 0:
        assert max(fullrows) == 2
    print(f"n={n}  individual profiles={len(rows)}  optimal profile sets={len(found)}"
          f"  max full rows={max(fullrows)}  all-full sets={fullrows.count(m)}"
          f"  min(nonempty proper width - 2k)={worst}")


def sharp(n):
    """Check every vertex and the two-factor collapse for the one-extra family."""
    r = (n - 1) // 2
    m = r + 3
    assert m == (n + 1) // 2 + 2
    private = [0] * m
    for x, y, *zs in product(range(2), repeat=n):
        z = zs + [0] * (len(zs) % 2)
        values = [x + 2 * y, x - 2 * y + 2]
        values.extend(x + z[j] - z[j+1] - 1 for j in range(0, len(z), 2))
        values.append(x + sum(z) - r - 1)
        assert len(values) == m and values[0] * values[1] == 3 * x
        assert values.count(0) >= 1
        if values.count(0) == 1:
            private[values.index(0)] += 1
    assert all(private)
    print(f"n={n:2d}  m={m:2d}  private vertices={private}  first two factors give 3x")


def sign_check(n):
    """No degree <= n/2 polynomial supported on a full row can be nonzero
    at an unbalanced point. Character equations give an independent rank test."""
    r = n // 2
    masks = [s for k in range(r+1, n+1) for s in combinations(range(n), k)]
    cube = list(product((-1, 1), repeat=n))
    chars = {x: [prod(x[i] for i in s) for s in masks] for x in cube}
    cases = sections = tested = 0
    for a in combinations_with_replacement(range(1, 5), n):
        cases += 1
        by_value = {}
        for x in cube:
            b = sum(u * v for u, v in zip(x, a))
            by_value.setdefault(b, []).append(x)
        for b, points in sorted(by_value.items()):
            sections += 1
            # On this section, the coefficient vector of the function values
            # must be orthogonal to every higher-degree character row.
            basis = []
            for v in zip(*(chars[x] for x in points)):
                w = eliminate(v, basis)
                if any(w):
                    col = next(i for i, a in enumerate(w) if a)
                    basis.append((col, w))
                    basis.sort()
                    if len(basis) == len(points):
                        break
            for j, x in enumerate(points):
                if b or any(sum(z for z, w in zip(x, a) if w == t) for t in set(a)):
                    tested += 1
                    unit = tuple(int(i == j) for i in range(len(points)))
                    assert not any(eliminate(unit, basis))
    print(f"n={n}  sorted positive normals={cases}  sections={sections}  forced zero entries={tested}")


def even_examples(n):
    rows = n // 2 + 1
    private = [0] * rows
    for u, v, *z in product((-1, 1), repeat=n):
        values = [z[j] - z[j+1] for j in range(0, len(z), 2)]
        values.extend([u + v + sum(z), u - v + sum(z)])
        assert len(values) == rows and 0 in values
        if values.count(0) == 1:
            private[values.index(0)] += 1
    assert all(private)
    print(f"n={n:2d}  two full rows attained  private vertices={private}")


if __name__ == "__main__":
    for n in range(1, 5):
        all_optimal_profiles(n)
    for n in (2, 4, 6):
        sign_check(n)
    for n in range(2, 13, 2):
        even_examples(n)
    normals = [(1,1,1,1), (-1,-1,1,1), (-1,1,1,1), (1,-1,1,1)]
    assert all(any(sum(a*b for a, b in zip(normal, x)) == 0 for normal in normals)
               for x in product((-1, 1), repeat=4))
    print("Four full rows cover the 4-cube.")
    for n in range(2, 15):
        sharp(n)
