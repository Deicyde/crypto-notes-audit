"""Exact finite checks for Forrelation.md and Queries.md. Uses only Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def w(i, j):
    return (-1) ** ((i & j).bit_count() % 2)


def vectors(n):
    return list(product((1, -1), repeat=n))


def dot(x, y):
    assert len(x) == len(y)
    return sum(a*b for a, b in zip(x, y))


def transform(x):
    # Independent of the direct double sum used for the small exhaustive check.
    c, d = list(x), 1
    while d < len(c):
        for a in range(0, len(c), 2*d):
            for i in range(a, a+d):
                c[i], c[i+d] = c[i]+c[i+d], c[i]-c[i+d]
        d *= 2
    return c


def score(x, y):
    return dot(x, transform(y))


def edges(n):
    # Minimal multiple of four satisfying 25 Y² >= 9 N³, and maximal
    # nonnegative multiple of four satisfying 10000 R² <= N³.
    y = 4*(isqrt((9*n**3-1)//400)+1)
    r = 4*isqrt(n**3//160000)
    assert 25*(y-4)**2 < 9*n**3 <= 25*y*y
    assert 10000*r*r <= n**3 < 10000*(r+4)**2
    return y, r


def exhaustive(n):
    indices = range(n)
    signs = vectors(n)
    terms = [(i, j, w(i, j)) for i in indices for j in indices]
    counts = Counter(sum(x[i]*y[j]*a for i, j, a in terms)
                     for x in signs for y in signs)
    yes = {s: c for s, c in counts.items() if s >= 0 and 25*s*s >= 9*n**3}
    no = {s: c for s, c in counts.items() if 10000*s*s <= n**3}
    assert sum(counts.values()) == 4**n
    if n < 4:
        assert yes and not no
    else:
        assert all(s % 4 == 0 for s in counts)
        assert (min(yes), max(no)) == edges(n)
    print(f'N={n} pairs={sum(counts.values())} yes={sum(yes.values())} '
          f'no={sum(no.values())} other={sum(counts.values())-sum(yes.values())-sum(no.values())}')
    if n == 8:
        assert (min(counts), max(counts), min(yes), max(no)) == (-20, 20, 16, 0)
        print('N=8 direct distribution', sorted(counts.items()))


def moments(x, y):
    # All first and second moments, including the simultaneous random sign.
    n = len(x)
    s = score(x, y)
    acc = [[0]*(2*n+1) for _ in range(2*n+1)]
    for u, v, g in product(range(n), range(n), [1, -1]):
        a = [g*w(i, v)*x[i ^ u] for i in range(n)]
        b = [g*w(u, j)*w(u, v)*y[j ^ v] for j in range(n)]
        assert score(a, b) == s
        z = a+b+[1]
        for i, t in enumerate(z):
            for j, h in enumerate(z):
                acc[i][j] += t*h
    for i in range(2*n+1):
        for j in range(i, 2*n+1):
            expected = 0
            if i == j:
                expected = 2*n*dot(x, x) if i < n else 2*n*dot(y, y) if i < 2*n else 2*n*n
            elif i < n <= j < 2*n:
                expected = 2*w(i, j-n)*s
            assert acc[i][j] == expected


def bent(m):
    b = [1]
    while len(b) < m:
        b = b*3 + [-c for c in b]
    assert len(b) == m and sum(b)**2 == m
    return b


def nearest(a, b, parity=None):
    t = a//b
    return min((z for z in range(t-1, t+3) if parity is None or z % 2 == parity),
               key=lambda z: abs(z*b-a))


def witness(k, target):
    n = 2**k
    m = n if k % 2 == 0 else n//2
    ell = isqrt(m)
    if k == 2:
        plus, minus, tail = (0, 0, 0) if target else (2, 0, 0)
    elif k % 2 == 0:
        t = nearest(n*ell-2*ell-target, 2*ell, (target//4) % 2)
        rho = (target-n*ell+2*ell+2*t*ell)//4
        assert abs(rho) <= ell//2 and (t+rho) % 2 == 0
        plus, minus, tail = (t+rho)//2, (t-rho)//2, 0
        assert (n-2-2*t)*ell + 4*rho == target
    else:
        t = nearest(2*ell*m-target, 4*ell)
        assert 0 <= t <= m//2
        plus, minus = (t+1)//2, t//2
        u = ell-2*(plus-minus)
        tail = (2*ell*(m-2*t)-target)//2-u
        assert abs(tail) <= m and tail % 2 == 0
        assert 2*ell*(m-2*t)-2*(u+tail) == target
    assert 0 <= plus <= (m+ell)//2 and 0 <= minus <= (m-ell)//2
    if k <= 17:
        b = bent(m)
        assert transform(b) == [ell*c for c in b]
        x = b.copy()
        for sign, count in [(1, plus), (-1, minus)]:
            for i in [j for j in range(m) if b[j] == sign][:count]:
                x[i] *= -1
        if k % 2:
            x += [1]*((m+tail)//2) + [-1]*((m-tail)//2)
        y = b*(n//m)
        if k > 2:
            y[0] = -1
        assert score(x, y) == target


def copy_pad(z, m):
    n = len(z)
    assert 2*m < n < 4*m
    return z + tuple(z[m+i % m] for i in range(n, 4*m))


def padding():
    # Verify the reduction on every pair of hard lists through M=4.
    for m in (1, 2, 4):
        for x, y in product(vectors(m), repeat=2):
            a = x + tuple(-c for c in x)*3
            b = tuple(-c for c in y) + y*3
            assert score(a, b) == 8*score(x, y)
            for n in range(2*m+1, 4*m):
                assert copy_pad(a[:n], m) == a and copy_pad(b[:n], m) == b
    print('Copy completion reconstructs every tensor for M=1,2,4 at every intervening length.')
    # For all M in the finite sample the same no witness works for every r.
    for e in range(11, 18):
        m = 2**e
        a = [w(1, i) for i in range(m)] + [1]*m
        b = [1]*(2*m)
        b[1] = -1
        assert score(a, b) == 0
    assert Q(1)+4*Q(1, 8)+4*Q(1, 64)+5*Q(1, 40) == Q(27, 16)
    assert 25*27**2 < 9*32**2*2
    print('Constant completion: checked ceiling < 3/5 and zero witnesses for M=2^11 through 2^17.')


if __name__ == '__main__':
    for size in (1, 2, 4, 8):
        exhaustive(size)
    for pair in product(vectors(4), repeat=2):
        moments(*pair)
    for pair in [
        ([1]*8, [1]*8), ([-1]+[1]*7, [-1]+[1]*7),
        ([1, 1, 1, -1]*2, [1, 1, 1, -1]*2), (list(range(8)), list(range(-7, 1))),
        ([-8]+[0]*7, [1]*8),
    ]:
        moments(*pair)
    print('All moments agree for all 256 N=4 pairs and five N=8 pairs including non-sign inputs.')
    for k in range(2, 257):
        y, r = edges(2**k)
        for target in (y, r):
            witness(k, target)
        assert (y-2*r)**2 < 2**(3*k) if k >= 3 else y == 8 and r == 0
    print('Endpoint witnesses agree for k=2..256 by counts, k=2..17 by actual transforms.')
    p = lambda f: Q(3, 32)+Q(29, 32)*((1+f)/2)**2
    assert p(Q(3, 5)) >= Q(2, 3) and p(Q(1, 100)) <= Q(1, 3)
    print('Two-trial minimum yes and maximum no bounds:', p(Q(3, 5)), p(Q(1, 100)))
    padding()
