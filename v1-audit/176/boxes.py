"""Exact comparison tests for a finite replacement of one-variable LP gates."""
from itertools import product
from math import inf

if not __debug__:
    raise RuntimeError("Run without -O")

L, H, J, K = 16, 32, 64, 4096
grid = list(product((-inf, -1, 0, 1, inf), repeat=2))


def clip(x):
    return L if x == inf else -L if x == -inf else x


def affine(b, B, w):
    # Infinity only enters a nonzero term, and only from above.
    return b + sum(t*x for t, x in zip(B, w) if t)


def real_or_extended(a, b, c, B, C, w):
    """Take the supremum from below. Evaluate the limiting interval analytically."""
    if -inf in w:
        return -inf
    r, u = affine(b, B, w), affine(c, C, w)
    if a == -1:  # p >= max(0,-r)
        return inf if u > 0 else u*max(0, -r)
    if r < 0:
        return -inf
    if u <= 0:
        return 0
    if a == 0:
        return inf
    return 0 if r == 0 else u*r


def vertices(a, r, low):
    # Intersect all pairs of sides of the box and the additional half-plane.
    lines = [(1, 0, 0), (1, 0, H), (0, 1, low), (0, 1, J), (a, -1, r)]
    points = set()
    for i, (x, y, z) in enumerate(lines):
        for X, Y, Z in lines[:i]:
            d = x*Y-X*y
            if not d:
                continue
            assert abs(d) == 1
            p, s = (z*Y-Z*y)//d, (x*Z-X*z)//d
            if 0 <= p <= H and low <= s <= J and a*p <= r+s:
                points.add((p, s))
    assert points
    return points


def box(a, b, c, B, C, w):
    t = tuple(map(clip, w))
    r, u = affine(b, B, t), affine(c, C, t)
    low = max(0, 1-L-min(t))
    V = vertices(a, r, low)
    assert all(isinstance(u*p-K*s, int) for p, s in V)
    return max(u*p-K*s for p, s in V)


pairs = naive = ties = total = 0
for a, b, c in product((-1, 0, 1), repeat=3):
    for B, C in product(list(product((0, 1), repeat=2)), repeat=2):
        args = a, b, c, B, C
        z = [real_or_extended(*args, w) for w in grid]
        score = [box(*args, w) for w in grid]
        raw = [real_or_extended(*args, tuple(map(clip, w))) for w in grid]
        for i, j in product(range(len(grid)), repeat=2):
            if z[i] < z[j]:
                assert score[i] < score[j]
                pairs += 1
                naive += raw[i] >= raw[j]
            elif z[i] == z[j] and score[i] < score[j]:
                ties += 1
        for i in range(len(grid)):
            assert max(clip(y) for x, y in zip(score, z) if x <= score[i]) == clip(z[i])
        total += 1
print(total, "maximization gates,", len(grid), "input pairs each")
print(pairs, "strict comparisons preserved,", naive, "lost by direct replacement")
print(ties, "ordered pairs with equal values but different scores before recoding")

# A pair of input wires, both with nonzero coefficients.
args = 1, 1, 1, (1, 2), (0, 0)
for x, y in product((0, 1), repeat=2):
    w = (0 if x else -inf, inf if y else 0)
    value = real_or_extended(*args, w)
    raw = real_or_extended(*args, tuple(map(clip, w)))
    score = box(*args, w)
    assert (value > 0) == (score > 0) == bool(x)
    print(x, y, "true", value, "direct", raw, "box", score)
