"""Finite checks of the witness in Exception.md and the exponents of the proof."""
from collections import defaultdict
from itertools import product
from math import isqrt
from random import Random


def model(t, prefixes, r, b, e):
    """Use 2t prefix bits, one selector, r free red and b free blue bits."""
    assert min(r, b) >= e + 1 and e >= 1
    n = 2*t + 1 + r + b
    assert t == isqrt(n-1)+1
    # Bound sqrt(n) on a rational grid to verify the rounded prefix count.
    den = 1000
    rt = isqrt(n*den*den)
    upper = rt + (rt*rt != n*den*den)
    assert prefixes**den <= 1 << (2*t*den-upper)
    assert 1 << (2*t*den-rt) < (prefixes+1)**den
    size = 1 << n
    rand = Random(n)
    # The map g flips when either marked bit changes, with arbitrary other values.
    h = [rand.getrandbits(1) for _ in range(1 << (n-2))]
    cells = defaultdict(list)
    f, g, views = {}, {}, [{}, {}]
    redmask = (1 << (2*t+1+r))-1
    for x in range(size):
        prefix, selector = x >> (r+b+1), (x >> (r+b)) & 1
        # Use the high bits and b-1 blue bits as one component of the table address.
        blue, red = x & ((1 << b)-1), x >> b
        addr = (red >> 1) * (1 << (b-1)) + (blue >> 1)
        g[x] = h[addr] ^ (blue & 1) ^ (red & 1)
        f[x] = g[x] if prefix < prefixes else 0
        kind = selector if prefix < prefixes else 2
        name = (prefix, selector, kind, red if kind == 0 else blue if kind == 1 else 0, f[x])
        cells[name].append(x)
        views[0][x] = name, blue
        views[1][x] = name, red
        assert (red & redmask) == red
    bad = [0, 0]
    checks = 0
    for members in cells.values():
        reds = {x >> b for x in members}
        blues = {x & ((1 << b)-1) for x in members}
        assert {((i << b) ^ j) for i, j in product(reds, blues)} == set(members)
        assert len(reds)*len(blues) == len(members)
        assert len({f[x] for x in members}) == 1
        for i, side in enumerate([reds, blues]):
            if len(side) < 1 << e:
                bad[i] += len(members)
        for x in members:
            red, blue = x >> b, x & ((1 << b)-1)
            assert g[x ^ 1] != g[x] and g[x ^ (1 << b)] != g[x]
            for i, j in product(reds, blues):
                left, right = (i << b) | blue, (red << b) | j
                y = x ^ left ^ right
                assert views[0][x] == views[0][left]
                assert views[1][x] == views[1][right]
                assert views[0][y] == views[0][right]
                assert views[1][y] == views[1][left]
                checks += 1
    planted = (size >> (2*t)) * prefixes
    assert bad == [planted//2]*2
    agreement = sum(f[x]==g[x] for x in range(size))
    assert 2*agreement == size + planted and 2*sum(f.values()) == planted
    print(f"n={n} cells={len(cells)} combinations={checks} "
          f"bad={bad} agreement={agreement}/{size} distance to zero={sum(f.values())}")


def bounds(n):
    radius = 2**18 + 250
    k = 3 << radius
    den = 2*10**13*k  # L=n/den
    t = isqrt(n-1) + 1
    assert isqrt(n) >= 10**14*k
    assert n >= 25*den**2
    # Compare the raw concentration exponent with L+4 by cross multiplication.
    assert 4*n*den >= 352*15*10**10*k*(n+4*den)
    assert n*den >= (n+4*den)*10**9
    assert n >= 48*t*10**9 and n-2*t-1 >= 2*((n+10**9-1)//10**9 + 1)
    # With K=2^(8t), eta=2^(-3t-2), check K*eta^2 and K^4/2^k'.
    assert 2*t-4 >= n.bit_length()
    assert n >= (32*t+4*t+3+3*t+2)*10**9
    Eceil = (n+10**9-1)//10**9
    s = (2*n+10**9-1)//10**9
    assert min(s,n-12*s) >= 2*Eceil-1
    assert (899*n-10**9)*den >= (n+2*den)*10**9
    print("checked", n.bit_length(), "bit input length, square:", t*t == n)


model(4, 21, 2, 2, 1)
model(4, 16, 4, 3, 2)
for n in [1 << 524900, (1 << 524900)+1, (1 << 524901)-1, 1 << 600000]:
    bounds(n)
