"""Exact test for attaining the per-vertex, per-coordinate bound. Python 3.10+."""
from itertools import permutations, product
from math import gcd


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask -= b


def direction(vector):
    scale = gcd(*vector)
    if not scale:
        return ()
    if next(x for x in vector if x) < 0:
        scale = -scale
    return tuple(x // scale for x in vector)


def traces(n):
    # Store images of all vertices in the quotient by the current span.
    # Pivoting on a new vector v maps each x to v[i] x - x[i] v.
    # Only directions matter. Zero represents membership in the span.
    N = 1 << n
    vertices = tuple(tuple((x >> i) & 1 for i in range(n)) for x in range(N))
    perm = [tuple(sum(y[j] << i for i, j in enumerate(p)) for y in vertices)
            for p in permutations(range(n))]
    frontier = [tuple(direction(y) for y in vertices)]
    representatives = []
    seen = set()
    while frontier:
        images = frontier.pop()
        mask = sum(1 << x for x in range(N) if not images[x])
        if mask in seen:
            continue
        representatives.append(mask)
        ids = list(bits(mask))
        seen.update(sum(1 << p[x] for x in ids) for p in perm)
        forbidden = {images[1 << i] for i in range(n)}
        assert () not in forbidden
        for v in sorted(set(images) - forbidden - {()}):
            i = next(j for j in range(n) if v[j])
            frontier.append(tuple(direction(tuple(v[i] * a - w[i] * b
                                                  for a, b in zip(w, v)))
                                  if w else () for w in images))
    return representatives, seen


def translate(mask, y):
    return sum(1 << (x ^ y) for x in bits(mask))


def decision(n):
    reps, through_zero = traces(n)
    N = 1 << n
    size = (n + 1) // 2 + 1
    rows = sorted(through_zero, key=lambda m: (-m.bit_count(), m))
    capacity = rows[0].bit_count()

    def cover(need, count):
        if not need:
            return ()
        if need.bit_count() > count * capacity:
            return None
        y = next(bits(need))
        for row in rows:
            if row.bit_count() + (count - 1) * capacity < need.bit_count():
                break
            plane = translate(row, y)
            rest = cover(need & ~plane, count - 1)
            if rest is not None:
                return (plane,) + rest
        return None

    cube = (1 << N) - 1
    for first in sorted(reps, key=lambda m: (-m.bit_count(), m)):
        ans = cover(cube ^ first, size - 1)
        if ans is not None:
            assert 1 + len(ans) == size
            missing = cube ^ first
            for row in ans:
                missing &= ~row
            assert not missing
            return len(through_zero), len(reps), capacity, True
    return len(through_zero), len(reps), capacity, False


# Coordinates here are signs. Each pair (normal, rhs) defines a row.
# Start with the two-equation diagonal cover of a pair of coordinates.
pair = [((1, 1), 0), ((1, -1), 0)]
witnesses = {
    1: [((1,), -1), ((1,), 1)],
    2: pair,
    3: [((1, 1, 1), -1), ((1, 1, 1), 1), ((1, 1, -2), 0)],
    4: [(v + (0, 0), b) for v, b in pair] + [((0, 0) + v, b) for v, b in pair],
    5: [((1, 1, 1, 2 * a, b), 0) for a, b in product((-1, 1), repeat=2)],
    6: [(v, 0) for v in [(1, -1, -1, 1, 1, -1), (3, -2, 1, -1, 2, 1),
                          (1, 1, -1, -1, -1, -1), (1, 1, -1, 1, -1, -1),
                          (1, 1, 1, -1, -1, 1)]],
}

print("n  traces-through-0  orbits  max-size  equality  minimum  redundant-in-witness")
for n, rows in witnesses.items():
    private = set()
    for vertex in product((-1, 1), repeat=n):
        hits = [i for i, (v, b) in enumerate(rows)
                if sum(x * y for x, y in zip(vertex, v, strict=True)) == b]
        assert all(any(rows[i][0][j] for i in hits) for j in range(n))
        if len(hits) == 1:
            private.add(hits[0])
    count, orbits, capacity, eq = decision(n)
    assert len(rows) == (n + 1) // 2 + 1 + int(not eq)
    print(n, count, orbits, capacity, eq, len(rows), len(rows) - len(private))
