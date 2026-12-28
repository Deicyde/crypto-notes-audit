"""Independent F5 check by direct evaluation and affine rank. Python 3.10+."""
from collections import Counter
from itertools import combinations, product


def eligible(n, points):
    faces = [sum(1 << i for i, x in enumerate(points) if x[j] == u and x[k] == v)
             for j, k in combinations(range(n), 2) for u, v in product((-1, 1), repeat=2)]
    for a in product(range(5), repeat=n):
        if next(filter(bool, a), 0) != 1:
            continue
        support = sum(1 << j for j, c in enumerate(a) if c)
        if support.bit_count() < 3:
            continue
        hits = [0] * 5
        for i, x in enumerate(points):
            hits[sum(c * z for c, z in zip(a, x)) % 5] |= 1 << i
        for b, h in enumerate(hits):
            if all(h & face for face in faces):
                yield a, b, support, h


def signed(c):
    return min(c, (-c) % 5)


def first_type(a, b):
    return min((tuple(sorted(signed(u * c % 5) for c in a)), u * b % 5)
               for u in (1, 2, 3, 4))


def pair_type(a, d, e):
    # For a nonzero first coefficient, use the unique sign taking it to 1 or 2.
    def aligned(c, t):
        if not c:
            return 0, signed(t)
        return (c, t) if c <= 2 else (5 - c, -t % 5)
    return tuple(sorted(aligned(c, t) for c, t in zip(a, d))), e


def affine_rank(points, mask):
    remaining = [x for i, x in enumerate(points) if (mask >> i) & 1]
    assert remaining
    base = remaining.pop()
    basis = {}
    for x in remaining:
        row = [(u - v) % 5 for u, v in zip(x, base)]
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in basis:
                inv = pow(row[j], -1, 5)
                basis[j] = [v * inv % 5 for v in row]
                break
            row = [(v - row[j] * w) % 5 for v, w in zip(row, basis[j])]
    return len(basis)


def check(n):
    m = (n + 1) // 2
    points = list(product((-1, 1), repeat=n))
    full = (1 << len(points)) - 1
    rows = list(eligible(n, points))
    first = {first_type(a, b): (a, s, h) for a, b, s, h in rows
             if m * h.bit_count() >= len(points)}
    if m == 2:
        assert not first
    pairs = 0
    ranks = Counter()
    for a, s, h in first.values():
        missed = full ^ h
        second = {}
        for d, e, t, k in rows:
            left = missed & ~k
            if left.bit_count() * (m - 1) > missed.bit_count() * (m - 2):
                continue
            if (s | t).bit_count() < 5:
                continue
            second[pair_type(a, d, e)] = t, left
        pairs += len(second)
        for t, left in second.values():
            if m == 3:
                ranks[affine_rank(points, left)] += 1
                continue
            for _, _, u, hit in rows:
                rest = left & ~hit
                if rest.bit_count() * 2 > left.bit_count():
                    continue
                if (s | u).bit_count() < 5 or (t | u).bit_count() < 5:
                    continue
                if (s | t | u).bit_count() < 7:
                    continue
                ranks[affine_rank(points, rest)] += 1
    assert all(r == n for r in ranks)
    print(f"n={n} eligible={len(rows)} first={len(first)} pairs={pairs} "
          f"affine ranks before final row={dict(sorted(ranks.items()))}")
    return len(rows), len(first), pairs, dict(ranks)


if __name__ == "__main__":
    assert check(3) == (0, 0, 0, {})
    assert check(5) == (472, 1, 0, {})
    assert check(7) == (65672, 5, 152, {7: 152})
