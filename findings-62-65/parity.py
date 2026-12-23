"""Exact finite checks of the signed block construction in Levels.md.

The six-label calculation directly composes the two input walks using
integer pairs for a + b*sqrt(2). The eight-label calculation extracts
both changed levels by triangular inversion. Neither tiny example
asserts the numerical threshold of Theorem 1.3.
"""
from collections import Counter
from itertools import permutations
from math import comb, factorial, perm

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def sign_on_block(g, m):
    if max(g[:m]) >= m:
        return 0
    inversions = sum(x > y for i, x in enumerate(g[:m]) for y in g[i+1:m])
    return (-1)**inversions


def compose(g, h):
    return tuple(g[i] for i in h)


def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))


def nonnegative(a, b):
    if a >= 0:
        return b >= 0 or a*a >= 2*b*b
    return b > 0 and 2*b*b >= a*a


def square(P):
    # Numerator of the probability of each product of two independent moves.
    real, radical = Counter(), Counter()
    for g, (a,b) in P.items():
        for h, (c,d) in P.items():
            z = compose(g,h)
            real[z] += a*c + 2*b*d
            radical[z] += a*d + b*c
    return {g:(real[g], radical[g]) for g in P}


def rows(P, k):
    for x in permutations(range(6),k):
        real, radical = Counter(), Counter()
        for g, (a,b) in P.items():
            y = tuple(g[i] for i in x)
            real[y] += a
            radical[y] += b
        yield real, radical


def collisions(P, k, denominator):
    a = b = 0
    for real, radical in rows(P,k):
        assert sum(real.values()) == denominator and sum(radical.values()) == 0
        for y, x in real.items():
            z = radical[y]
            a += x*x + 2*z*z
            b += 2*x*z
    return a,b


def direct():
    # t = 2, block = (0,1,2,3), point stabilizer H fixes 5.
    den = 2*factorial(6)
    base, changed = {}, {}
    for g in permutations(range(6)):
        b = 6*int(g[5] == 5)-1
        s = sign_on_block(g,4)
        base[g] = (2,b)
        changed[g] = (2+2*s,b-s)
    assert all(v == changed[inverse(g)] for g,v in changed.items())
    assert all(nonnegative(*v) for v in changed.values())
    assert sum(a for a,b in changed.values()) == den
    assert sum(b for a,b in changed.values()) == 0
    assert list(rows(base,2)) == list(rows(changed,2))
    assert collisions(changed,2,den) == (2*den**2,0)
    print("n=6, t=2: all 30 input rows identical, both scores exactly 2")
    old, new = square(base), square(changed)
    for k in (2,3,4):
        a,b = collisions(old,k,den**2)
        c,d = collisions(new,k,den**2)
        assert 4*a == (4+k)*den**4 and b == 0
        # delta = (2-sqrt(2))/30, delta^4 = (68 - 48*sqrt(2))/30^4.
        mult = comb(k+1,4)
        assert (c-a)*30**4 == 68*mult*den**4
        assert (d-b)*30**4 == -48*mult*den**4
        assert (c,d)==(a,b) if k<=2 else c>a and (c-a)**2 > 2*(d-b)**2
        print(f"  Output length {k}: base 1+{k}/4, increment {mult} times delta^4")


def levels():
    n, t = 8, 2
    m = t+2
    K = {g:sign_on_block(g,m) for g in permutations(range(n)) if max(g[:m])<m}
    assert len(K) == factorial(m)*factorial(n-m) and sum(K.values()) == 0
    square_counts = Counter()
    for g, a in K.items():
        for h, b in K.items():
            square_counts[compose(g,h)] += a*b
    assert all(square_counts[g]==a*len(K) for g,a in K.items())
    assert set(square_counts) == set(K)
    # A transposition in H and K pairs opposite signs on either side.
    tau = (1,0,2,3,4,5,6,7)
    assert tau[-1]==n-1 and all(K[compose(g,tau)] == K[compose(tau,g)] == -a
                              for g,a in K.items())
    trace, b = [], []
    for k in range(n//2+1):
        numerator = sum(a*perm(sum(g[i]==i for i in range(n)),k) for g,a in K.items())
        assert numerator == len(K)*comb(k+1,m)
        trace.append(numerator//len(K))
        b.append(trace[-1]-sum(comb(k,j)*v for j,v in enumerate(b)))
    assert b == [0,0,0,1,1]
    print(f"n=8, t=2: signed block size {len(K)}, idempotence and cancellation checked")
    print(f"  Signed traces through level four: {trace}")
    print(f"  Level increments in units of delta^4: {b}")


direct()
levels()
