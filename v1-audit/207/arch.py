"""Finite checks for the plotted cosine and the best cubic at frequency 1/3."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def score(x, y, z):
    return x*x+y*y+z*z-x*y-y*z-z*x


def optimum(n, degree):
    # For each possible input, record its contribution to every disallowed
    # coefficient of the unique multilinear representation, by inversion.
    forbidden = [s for s in range(1 << n) if s.bit_count() > degree]
    counts = {(0, 0, 0, 0): 1}
    for x in range(1 << n):
        toggle = sum(1 << j for j, s in enumerate(forbidden) if x & s == x)
        r = x.bit_count() % 3
        nxt = defaultdict(int)
        for (a, b, c, par), ways in counts.items():
            d = [a, b, c]
            d[r] += 1
            nxt[(*d, par)] += ways
            d[r] -= 2
            nxt[(*d, par ^ toggle)] += ways
        counts = nxt
    hist = defaultdict(int)
    for (a, b, c, par), ways in counts.items():
        if not par:
            hist[score(a, b, c)] += ways
    total = sum(hist.values())
    assert total == 2**(2**n - len(forbidden))
    assert all(v % 2 for v in hist)
    top = max(hist)
    print(f"n={n}: {total} degree <= {degree} tables, {hist[top]} maximizers, "
          f"best squared {Fraction(top, 4**n)}")
    return top


def even_slices(n):
    # Evaluate both restrictions of the exceptional-class indicator directly.
    t = -n % 3
    ans = []
    for last in (0, 1):
        sums = [0, 0, 0]
        for w in range(n):
            sums[w % 3] += comb(n-1, w) * (-1 if (w + last) % 3 == t else 1)
        ans.append(score(*sums))
    return ans


def through_endpoint(k):
    D = 2**k
    v = [1, 0, 0]
    old = 1
    above = []
    flips = 0
    for n in range(1, D+1):
        v = [v[r]+v[r-1] for r in range(3)]
        best = max(score(*(s*t for s, t in zip(signs, v)))
                   for signs in product((1, -1), repeat=3))
        N = 2**n
        assert best * 9 == ((2*N+1)**2 if n % 2 == 0 else 4*N*N+2*N+7)
        if n % 2 == 0:
            assert v[-n % 3] % 2 == 0
            if n <= 64 or n == D:
                assert even_slices(n) == [old, old]
        loss = Fraction(4*old - best, 4*old)
        assert 0 < loss < 1
        if n % 2 == 0:
            assert loss == Fraction(27, 4*N*N+4*N+28)
        else:
            assert loss == Fraction(3*(2*N-1), 4*(N+1)**2)
        # 1/D² <= sin²(pi/(3D)) < 10/(9D²). No floating-point tests.
        if n >= (2*k+1 if n % 2 else k+2):
            assert loss * D**2 < 1
            above.append(n)
            direction = 1
        else:
            assert loss * D**2 > Fraction(10, 9)
            direction = -1
        if n > 1 and direction != previous:
            flips += 1
        previous = direction
        old = best
    assert above[0] == k+2+(k % 2)
    print(f"D={D}: checked all {D} steps, first ratio above curve at n={above[0]}, "
          f"{flips} changes of side")


top = [optimum(n, 3) for n in range(6)]
assert top == [1, 3, 9, 31, 121, 381]
assert Fraction(top[4], 4*top[3]) == Fraction(121, 124)
for k in range(2, 11):
    through_endpoint(k)


def constrained(D, n):
    # A periodic degree-(D-1) witness on n bits versus an unrestricted
    # upper bound at n-1. The two endpoints need not be solved exactly.
    lo = (n-D)//2 + 1
    v = [0, 0, 0]
    old = [0, 0, 0]
    c = 1
    for i in range(n+1):
        v[i % 3] += c
        old[i % 3] += c * (n-i) // n
        c = c * (n-i) // (i+1)
    assert sum(old) == 2**(n-1) and sum(v) == 2**n
    t = max(range(3), key=v.__getitem__)
    V = [0, 0, 0]
    c = 1
    for i in range(n+1):
        guessed = lo + (i - lo) % D
        V[i % 3] += (-c if guessed % 3 == t else c)
        c = c * (n-i) // (i+1)
    best_old = max(score(*(s*t for s, t in zip(signs, old)))
                   for signs in product((1, -1), repeat=3))
    candidate = score(*V)
    assert candidate * D**2 > 4 * best_old * (D**2 - 1)
    print(f"D={D}, n={n}: one periodic witness beats the plotted factor "
          "times the unrestricted previous optimum")


for D, n in [(32, 36), (128, 400), (256, 1024), (1024, 16384)]:
    constrained(D, n)
