"""Finite checks for the sparse nonabelian lift. Python 3.10+, no dependencies.

UT3(F_p) has a faithful three-dimensional representation, so we use masks
of size at most two. The full image enumeration uses a separate cyclic base.
These checks do not test a limiting statement or general finite p-groups.
"""
from collections import deque
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("enable Python assertions")

# Entries (12, 23, 13) above the unit diagonal. Apply on the right, in order.
I, X, Y = (0, 0, 0), (1, 0, 0), (0, 1, 0)


def mul(a, b, p):
    x, y, z = a
    u, v, w = b
    return ((x+u) % p, (y+v) % p, (z+w+x*v) % p)


def inv(a, p):
    x, y, z = a
    return (-x % p, -y % p, (x*y-z) % p)


def masks(points):
    return [(x,) for x in points] + list(combinations(points, 2))


def recover(colors, values, p):
    # The empty mask gives I, whose three stored entries vanish. Add the
    # singleton terms, then the degree-two mixed differences.
    out = []
    for j in range(3):
        single = sum(values[x,][j] for x in colors)
        mixed = sum(values[x,y][j]-values[x,][j]-values[y,][j]
                    for x, y in combinations(colors, 2))
        out.append((single+mixed) % p)
    return tuple(out)


def flags(p):
    # Q = UT3 >= H = {y=0} >= 1. Left H-orbits are indexed by y.
    Q = list(product(range(p), repeat=3))
    H = {g for g in Q if g[1] == 0}
    S = H | {(0, y, 0) for y in range(p)}
    assert len(S) == p*p+p-1
    assert mul(X, Y, p) != mul(Y, X, p)

    def translate(R):
        # First send the first point to 1. Then move inside a left H-orbit.
        g = inv(R[0], p)
        a = mul(g, R[-1], p)
        h = mul((0, a[1], 0), inv(a, p), p)
        assert h in H
        t = mul(h, g, p)
        B = {mul(t, x, p) for x in R}
        assert B <= S and len(B) == len(R)
        return t, B

    wrong_side = 0
    for R in masks(Q):
        t, B = translate(R)
        wrong_side += int({mul(x, t, p) for x in R} != B)
    assert wrong_side > 0

    # Independent quotient maps from four free generators onto Q and P.
    base, target = (X, Y, I, I), (Y, I, X, Y)
    def path(start, word):
        g = start
        for letter in word:
            a, b = base[abs(letter)-1], target[abs(letter)-1]
            if letter > 0:
                yield g, b
                g = mul(g, a, p)
            else:
                g = mul(g, inv(a, p), p)
                yield g, inv(b, p)  # destination of the reverse traversal

    def selected(edges, R):
        z = I
        for color, b in edges:
            if color in R:
                z = mul(z, b, p)
        return z

    # [3, 2 4 2^-1] is invisible on every singleton but visible on a pair.
    witness = (3, 2, 4, -2, -3, 2, -4, -2)
    words = [witness, (1, 2, 3, -1, 4, -2, -3, -4) * 3,
             (1, -1, -1, 3, 2, 1, -4, -2, -3, 1, 4) * 5]
    tested = 0
    for word in words:
        edges = list(path(I, word))
        colors = sorted({a for a, _ in edges})
        values = {}
        for R in masks(colors):
            t, B = translate(R)
            values[R] = selected(edges, R)
            assert values[R] == selected(path(t, word), B)
            tested += 1
        full = selected(edges, colors)
        direct = I
        for letter in word:
            z = target[abs(letter)-1]
            direct = mul(direct, z if letter > 0 else inv(z, p), p)
        assert recover(colors, values, p) == full == direct
        if word == witness:
            assert full != I and all(values[x,] == I for x in colors)
            assert any(values[R] != I for R in combinations(colors, 2))
    print("UT3 p", p, "Q", len(Q), "S", len(S), "all singletons/pairs", len(masks(Q)),
          "translated word masks", tested, "singleton obstruction confirmed")


def exhaustive():
    # Q = C4 >= {0,2} >= 0, S = {0,2} union {0,1}. The free generators
    # shift by 1 and 0, and the target images are X and Y in UT3(F2).
    S = {0, 1, 2}
    assert all(any({(x+g) % 4 for x in R} <= S for g in range(4))
               for R in masks(range(4)))
    B = masks(sorted(S))
    slots = list(product(range(4), B))
    # A permutation is encoded exactly by the base displacement and the
    # right multipliers for all (starting sheet, mask) pairs.
    one = (0, (I,)*len(slots))
    steps = [(1, X), (0, Y), (-1, inv(X, 2)), (0, inv(Y, 2))]

    def advance(state, step):
        k, labels = state
        d, z = step
        origin = k + min(0, d)
        labels = tuple(mul(a, z, 2) if (g+origin) % 4 in mask else a
                       for a, (g, mask) in zip(labels, slots, strict=True))
        return (k+d) % 4, labels

    seen, todo = {one: I}, deque([one])
    while todo:
        state = todo.popleft()
        for j, step in enumerate(steps):
            new = advance(state, step)
            assert advance(new, steps[(j+2) % 4]) == state
            z = mul(seen[state], step[1], 2)
            if new in seen:
                assert seen[new] == z  # includes every return to the identity
            else:
                seen[new] = z
                todo.append(new)
    assert seen[one] == I and len(set(seen.values())) == 8
    assert len(seen) & (len(seen)-1) == 0
    # Independently recover the target from every image element. Each
    # translated copy of a mask must give the very same multiplier.
    lookup = {R: [j for j, (g, mask) in enumerate(slots)
                  if {(x+g) % 4 for x in R} == set(mask)] for R in masks(range(4))}
    for (_, labels), z in seen.items():
        values = {}
        for R, js in lookup.items():
            (values[R],) = {labels[j] for j in js}
        assert recover(range(4), values, 2) == z
    # A stabilizer of a point need not be in the target kernel.
    stab = [z for (k, labels), z in seen.items() if k == 0 and
            all(a == I for a in labels[:len(B)])]
    assert any(z != I for z in stab)
    print("base C4 target UT3(F2) lift: image", len(seen), "signed transitions", 4*len(seen),
          "recovered", len(seen), "target image", len(set(seen.values())), "point stabilizer", len(stab),
          "stabilizer target image", len(set(stab)))


for prime in (2, 3, 5):
    flags(prime)
exhaustive()
