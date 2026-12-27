"""Note 195. Multiply the actual finite factors modulo (z^3, X^P, Y^P).
All coefficients lie in the prime subfield. The final three variables a,b,w
are reduced using v^q=v only AFTER extracting the root. No random testing.
"""
from math import comb

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")


def accumulate(out, key, value):
    v = (out.get(key, 0) + value) % p
    if v:
        out[key] = v
    else:
        out.pop(key, None)


# Sparse keys are exponents of z,a,b,w,X,Y, in order.
def mon(z=0, a=0, b=0, w=0, X=0, Y=0, c=1):
    if z >= 3 or X >= P or Y >= P:
        return {}
    return {(z, a, b, w, X, Y): c % p}


def add(*args):
    out = {}
    for f in args:
        for key, v in f.items():
            accumulate(out, key, v)
    return out


def times(f, g):
    out = {}
    for (z, a, b, w, x, y), c in f.items():
        for (Z, A, B, W, X, Y), e in g.items():
            if z+Z < 3 and x+X < P and y+Y < P:
                accumulate(out, (z+Z, a+A, b+B, w+W, x+X, y+Y), c*e)
    return out


def power(f, n):
    # Frobenius powers, followed by at most p-1 multiplications at each digit.
    out = mon()
    while n:
        for _ in range(n % p):
            out = times(out, f)
        f = {tuple(p*j for j in key): c for key, c in f.items()
             if p*key[0] < 3 and p*key[4] < P and p*key[5] < P}
        n //= p
    return out


def matrix_product(m, n):
    return tuple(tuple(add(times(m[i][0], n[0][j]), times(m[i][1], n[1][j]))
                       for j in range(2)) for i in range(2))


def coordinates(k):
    one = mon()
    R = ((one, {}), ({}, one))
    for i in range(k):
        r = q**i
        U = ((one, add(mon(z=1, X=h*r), mon(z=1, X=h*q*r, c=-1))), ({}, one))
        V = ((one, {}), (add(mon(z=1, Y=r), mon(z=1, Y=q*r, c=-1)), one))
        R = matrix_product(matrix_product(U, V), R)
    g = ((add(one, mon(z=2, w=1)), mon(z=1, a=h)),
         (mon(z=1, b=1), add(one, mon(z=2, a=h, b=1), mon(z=2, w=1, c=-1))))
    G = matrix_product(g, R)

    def coeff(f, n):
        return {(0,)+key[1:]: v for key, v in f.items() if key[0] == n}

    return coeff(G[0][1], 1), coeff(G[0][0], 2)


def canon(n):
    return 0 if n == 0 else 1+(n-1) % (q-1)


def root(f):
    ans = {}
    for (z, a, b, w, x, y), c in f.items():
        assert z == 0 and x < P and y < P
        accumulate(ans, (canon(a+x), canon(b+y), canon(w)), (-1)**((x+y) % 2)*c)
    return ans


def expected(n):
    # w^r (w^h - a b^h)^s expanded in a,b,w.
    s, r = divmod(n, h)
    out = {}
    for j in range(s+1):
        accumulate(out, (j, h*j, r+h*(s-j)), (-1)**j * comb(s, j))
    return out


def check(k):
    global P
    P = q**k
    A, W = coordinates(k)
    tests = list(range(q)) if k == 2 else [q-h]
    for n in tests:
        assert P > h*n
        got = root(power(W, n))
        assert got == expected(n), (p, k, n)
        if n == q-h:
            assert max(key[0] for key in got) == h-1
    print(f"q={q}, k={k}, P={P}: {len(tests)} basis images verified, "
          f"row degree of root(w^{q-h}) = {h-1}")
    for s in range(1, k):
        assert h*(q**s+h-1) < P
        gap = add(power(A, q**s), times(mon(c=-1), A))
        out = root(times(gap, power(W, h-1)))
        assert out == ({(1, h-1, 0): 1} if s == k-1 else {})
        print(f"  s={s}: root((A^(q^s)-A) w^(h-1)) =",
              f"a b^{h-1}" if out else "0")


if __name__ == "__main__":
    for p, h in ((2, 8), (3, 9)):
        q = h*h
        for k in (2, 3):
            check(k)
