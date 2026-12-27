"""Direct projective-line calculations in two copies of the field with 25^24 elements."""


def elt(x, y):
    return x % 5 + 5 * (y % 5)


# Encode x + y*u by x + 5*y. Multiplication uses u^2 = 2.
F = range(25)
ADD = [[elt(x % 5 + y % 5, x // 5 + y // 5) for y in F] for x in F]
MUL = [[elt((x % 5)*(y % 5) + 2*(x // 5)*(y // 5),
            (x % 5)*(y // 5) + (x // 5)*(y % 5)) for y in F] for x in F]
INV = {x: MUL[x].index(1) for x in F if x}
N = 24
CARD = 25**N
ONE = (1,) + (0,)*(N-1)
Z = (0, 1) + (0,)*(N-2)


def add(x, y):
    return tuple(ADD[i][j] for i, j in zip(x, y))


def scale(t, x):
    return tuple(MUL[t][i] for i in x)


def neg(x):
    return scale(4, x)


def check(a, expected):
    def mul(x, y):
        out = [0] * (2*N-1)
        ys = [(i, j) for i, j in enumerate(y) if j]
        for i, u in enumerate(x):
            if u:
                table = MUL[u]
                for j, v in ys:
                    out[i+j] = ADD[out[i+j]][table[v]]
        for i in range(N-1):
            out[i] = ADD[out[i]][MUL[a][out[N+i]]]
        return tuple(out[:N])

    def power(x, n):
        u = ONE
        while n:
            if n % 2:
                u = mul(u, x)
            x = mul(x, x)
            n //= 2
        return u

    # Frobenius orbit has size 24, certifying the binomial quotient is a field.
    assert power(Z, N) == scale(a, ONE)
    orbit = {power(Z, 25**j) for j in range(N)}
    assert len(orbit) == N and power(Z, CARD) == Z

    # Square roots via the odd and 2-primary parts of the multiplicative group.
    odd = CARD-1
    while odd % 2 == 0:
        odd //= 2
    order = (CARD-1)//odd
    g = power(Z, odd)
    assert power(g, order//2) == neg(ONE)
    table = {power(g, 2*i): power(g, i) for i in range(order//2)}

    def root(x):
        y = power(x, (odd+1)//2)
        adjust = table.get(power(x, CARD-1-odd))
        if adjust is None:
            assert power(x, (CARD-1)//2) == neg(ONE)
            return None
        result = mul(y, adjust)
        assert mul(result, result) == x
        return result

    ordered = set()
    for c in range(1,25):
        r = root(add(ONE, scale(MUL[4][c], Z)))
        if r is None:
            continue
        for sign in [1,4]:
            u = scale(3, add(neg(ONE), scale(sign, r)))
            v = add(u, ONE)
            assert mul(u,v) == scale(c, Z)
            iu, iv = [mul(Z, power(w, CARD-2)) for w in (u,v)]
            assert mul(iu,u) == mul(iv,v) == Z
            for t in range(1,25):
                x, y = scale(t,u), scale(t,v)
                assert add(y, neg(x)) == scale(t, ONE)
                assert scale(INV[t], add(iu,neg(iv))) == scale(INV[MUL[c][t]],ONE)
                ordered.add((x,y))
    assert len(ordered) == 2*expected
    assert all((y,x) in ordered for x,y in ordered)
    assert len({x for x,y in ordered}) == len(ordered)

    # Test the four concrete edges and both pairs of common endpoints.
    r = root(add(ONE, scale(4, mul(Z,Z))))
    assert r is not None
    x = scale(3, add(neg(add(scale(2,Z),ONE)),r))
    y = add(x,ONE)
    cycle = [x,y,neg(x),neg(y)]
    assert len(set(cycle)) == 4
    ix, iy = [mul(Z, power(w,CARD-2)) for w in (x,y)]
    assert mul(ix,x) == mul(iy,y) == Z
    assert add(ix,iy) == neg(ONE)
    assert any(x[1:]) and any(add(x,y)[1:])
    assert any(add(ix,neg(iy))[1:])
    print(f"a={a%5}+{a//5}u  degree={N}  discriminants=24  ordered={len(ordered)}  "
          f"pairs={len(ordered)//2}  four-cycle=yes")


if __name__ == '__main__':
    check(elt(1,2), 0)
    check(elt(2,1), 576)
