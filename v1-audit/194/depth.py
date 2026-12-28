"""Check the vertex groups and the finite actions in Depth.md."""
from itertools import product

points = list(product(range(3), repeat=2))[1:]
identity = tuple(range(8))


def matrix(a, b, c, d):
    return tuple(points.index(((a*x+b*y) % 3, (c*x+d*y) % 3)) for x, y in points)


def mul(g, h):
    return tuple(g[i] for i in h)


def inverse(g):
    out = [0] * len(g)
    for i, j in enumerate(g):
        out[j] = i
    return tuple(out)


def close(gens):
    group = {identity}
    stack = [identity]
    while stack:
        g = stack.pop()
        for h in gens:
            x = mul(g, h)
            if x not in group:
                group.add(x)
                stack.append(x)
    return group


def derived(group):
    return close({mul(mul(x, y), inverse(mul(y, x))) for x in group for y in group})


def sizes(group):
    orders = [len(group)]
    while len(group) > 1:
        group = derived(group)
        assert len(group) < orders[-1]
        orders.append(len(group))
    return orders


U, V = matrix(1, 1, 0, 1), matrix(1, 0, -1, 1)
Z, T = matrix(-1, 0, 0, -1), matrix(-1, 0, 0, 1)
A, B, first = close([T, U]), close([U, V]), close([T, U, V])
assert derived(A) == close([U])
assert derived(derived(B)) == {identity, Z}
assert {x for x in B if mul(x, x) == identity} == {identity, Z}
assert all(mul(mul(g, U), inverse(g)) != inverse(U) for g in B)
for g in B - {identity}:
    assert Z in close({mul(mul(h, g), inverse(h)) for h in B})
assert sizes(A) == [6, 3, 1] and sizes(B) == [24, 8, 2, 1]
assert sizes(first) == [48, 24, 8, 2, 1]
print("Derived subgroup orders for A, B, first coordinate:", sizes(A), sizes(B), sizes(first))

# Base-eight digits in order from left to right, with digit zero least significant.
negative = [x > Z[x] for x in identity]
assert all(negative[x] != negative[Z[x]] for x in identity)


def act(r, i, M, controlled=True):
    scale = 8**i
    twist = mul(mul(T, M), T)
    out = []
    for j in range(8**r):
        digit = (j // scale) % 8
        use_twist = controlled and i > 0 and negative[(j // (scale // 8)) % 8]
        nxt = (twist if use_twist else M)[digit]
        out.append(j + (nxt - digit)*scale)
    assert len(set(out)) == 8**r
    return tuple(out)


for r in range(1, 6):
    one = tuple(range(8**r))
    a = act(r, 0, T)
    for i in range(r):
        u, v = act(r, i, U), act(r, i, V)
        b = mul(a, u)
        assert mul(a, a) == one and mul(b, b) == one
        assert mul(mul(a, b), a) == mul(mul(b, a), b)
        assert mul(a, inverse(b)) == u
        assert mul(mul(u, v), u) == mul(mul(v, u), v)
        uv = mul(u, v)
        a = mul(mul(uv, uv), uv)
        assert a == act(r, i, Z, False)
    assert mul(a, a) == one
    assert all(x != y for x, y in enumerate(a))
    print(f"r={r}: all relations passed on {len(one)} points, final involution has no fixed points")
