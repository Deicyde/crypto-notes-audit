"""Exact elimination on the binary grid of Note 195, one byte per field element."""
from itertools import product

F = range(64)
Q = tuple(product(range(2), repeat=3))
one, x, y = (0, 0, 0), (1, 0, 0), (0, 1, 0)


def compose(g, h):
    a, b, c = g
    u, v, w = h
    return a ^ u, b ^ v, c ^ w ^ (a & v)


def inv(g):
    a, b, c = g
    return a, b, c ^ (a & b)


def field_product(a, b):
    # t^6 + t + 1
    v = 0
    while b:
        if b & 1:
            v ^= a
        b >>= 1
        a <<= 1
        if a & 64:
            a ^= 67
    return v


mul = [bytes([field_product(a, b) for b in F] + [0]*192) for a in F]
assert all(set(mul[i][:64]) == set(F) for i in F if i)
reciprocal = [0] + [mul[i].index(1) for i in range(1, 64)]


def powers(a, n):
    r = [1]
    while len(r) < n:
        r.append(mul[r[-1]][a])
    return r


def rank(rows, width):
    pivots = {}
    for z in rows:
        while z:
            top = (z.bit_length() - 1) // 8
            c = z >> (8 * top)
            if top not in pivots:
                pivots[top] = (z.to_bytes(top + 1, 'little').translate(mul[reciprocal[c]]), {})
                break
            raw, cache = pivots[top]
            if c not in cache:
                cache[c] = int.from_bytes(raw.translate(mul[c]), 'little')
            z ^= cache[c]
    assert len(pivots) <= width and all(i < width for i in pivots)
    return len(pivots)


def voltage(a, b, reverse):
    if not (a and b):
        return one
    g = compose(x if a >= 32 else one, y if b >= 32 else one)
    return inv(g) if reverse else g


def reduced(reverse, field, n):
    # Arbitrary values on an n by n grid of trivial crossings determine a
    # bivariate polynomial of degree below n in each variable on each sheet.
    anchors = range(1, n+1)
    outside = sorted(set(field) - set(anchors))
    assert all(voltage(a, b, reverse) == one for a, b in product(anchors, repeat=2))
    for a, b in product(outside, repeat=2):
        ca = {voltage(a, j, reverse) for j in anchors}
        rb = {voltage(i, b, reverse) for i in anchors}
        assert len(ca) == len(rb) == 1
        right, left = ca.pop(), inv(rb.pop())
        row = bytes(mul[u][v] for u in powers(a, n) for v in powers(b, n))
        at = [int.from_bytes(row, 'little') << (8*n*n*t) for t in range(len(Q))]
        for g in Q:
            t = compose(g, right)
            s = compose(compose(g, voltage(a, b, reverse)), left)
            yield at[Q.index(t)] ^ at[Q.index(s)]


def raw(reverse, field, n):
    # Direct equation (3.1) without eliminating the row and column variables.
    block = len(field) * n
    for a, b, g in product(field, field, Q):
        h = compose(g, voltage(a, b, reverse))
        i = 2 * block * Q.index(g) + field.index(a) * n
        j = 2 * block * Q.index(h) + block + field.index(b) * n
        yield ((int.from_bytes(bytes(powers(b, n)), 'little') << (8*i)) ^
               (int.from_bytes(bytes(powers(a, n)), 'little') << (8*j)))


def test():
    assert all(compose(g, inv(g)) == one for g in Q)
    assert {compose(compose(a, b), c) for a in (one, x) for b in (one, y)
            for c in (one, (0, 0, 1))} == set(Q)
    assert compose(x, y) != compose(y, x)
    for reverse in (False, True):
        small = [0, 1, 2, 3, 32, 33, 34]
        width = 2 * len(Q) * len(small) * 3
        dim = width - rank(raw(reverse, small, 3), width)
        r = len(Q) * 3**2
        assert dim == r - rank(reduced(reverse, small, 3), r)
        print("reversed" if reverse else "as printed")
        print(f"  Seven labels per axis, degree 2, raw and reduced nullities {dim}")
        width = len(Q) * 17**2
        constraint_rank = rank(reduced(reverse, F, 17), width)
        dim = width - constraint_rank
        assert dim == (1089 if reverse else 2177)
        print(f"  Full 64 by 64, degree 16: {width} remaining variables, rank {constraint_rank}")
        print(f"  Original 32768 by 17408 matrix: rank {17408-dim}, nullity {dim}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    test()
