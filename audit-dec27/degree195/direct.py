"""Multiply actual factors B1 B0 on a row. Work modulo z^4, X^P, Y^P.
The row parameter t is reduced by t^q=t only after both extractions.
For b=0 or 1 the calculation is over the prime subfield."""
if not __debug__:
    raise RuntimeError("Use an ordinary Python invocation.")


def add(out, key, c):
    new = (out.get(key, 0) + c) % p
    if new:
        out[key] = new
    else:
        out.pop(key, None)


def plus(a, b):
    out = a.copy()
    for key, c in b.items():
        add(out, key, c)
    return out


def mul(a, b):
    out = {}
    for (z, x, y, t), c in a.items():
        for (w, i, j, r), d in b.items():
            if z+w < 4 and x+i < P and y+j < P:
                add(out, (z+w, x+i, y+j, r+t), c*d)
    return out


def power(a, n):
    f = one
    while n:
        if n % 2:
            f = mul(f, a)
        n //= 2
        if n:
            a = mul(a, a)
    return f


def entry(row, z):
    return {(0, x, y, t):v for (w, x, y, t), v in row.items() if w == z}


def image(H, s, b):
    # g = u2(b) u1(t). Its first row is independent of b.
    left, right = one, {(1, 0, 0, h):1}
    for k in (q, 1):
        upper = {(1, k*h, 0, 0):1, (1, k*h*q, 0, 0):-1}
        lower = {(1, 0, k, 0):1, (1, 0, k*q, 0):-1}
        right = plus(right, mul(left, upper))
        left = plus(left, mul(right, lower))
    A = entry(right, 1)
    U = entry(right, 3)
    diff = plus(power(A, s*q), {k:-v for k, v in power(A, s).items()})
    poly = mul(diff, power(U, H))
    out = {}
    for (z, x, y, t), v in poly.items():
        r = (t+x-1) % (q-1)+1 if t+x else 0
        add(out, r, v*(-1)**x*(-b)**y)
    return out


for p, h in [(2,8),(3,9)]:
    q, P = h*h, h**4
    one = {(0,0,0,0):1}
    for j in range(1,2*h+1):
        H = (j*h-1)//2
        s = j*h-2*H
        assert 1 <= s <= 2 and h*(s*q+H) < P
        assert image(H, s, 0) == {}
        assert image(H, s, 1) == {j:1}
    print(f"q={q} P={P} all {2*h} row monomials verified at b=1 and zero at b=0")
