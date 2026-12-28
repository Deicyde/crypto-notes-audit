"""Exact checks for a separation between joint and individual entropy requirements."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def recenter(y, a, b, q):
    w, x, z, t = y
    return ((w + a*x + b*z + a*b*t) % q, (x + b*t) % q, (z + a*t) % q, t)


def small(q):
    # These primes test the finite mask identities only, not the field threshold.
    jets = list(product(range(q), repeat=4))
    zero = jets[0]
    m = len(jets)
    hist = Counter()
    for y in jets:
        # One extra independent uniform jet drives the exact recoupling.
        for r in jets:
            w = r if y == zero else (zero if r == zero else y)
            hist[w, y == zero] += 1
    assert all(hist[w, True] == 1 and hist[w, False] == m-1 for w in jets)
    assert sum(y[0] == 0 and y != zero for y in jets) == q**3 - 1
    for a, b in product(range(q), repeat=2):
        shifted = [recenter(y, a, b, q) for y in jets]
        assert sorted(shifted) == jets and shifted[0] == zero
        assert all(y[3] == z[3] for y, z in zip(jets, shifted))
        for coord in (0, 3):
            assert sum(z[coord] != 0 for z in shifted) == m - q**3
    print('prime', q, 'mask pairs', m**2, 'translated jet checks', m*q*q)


def bounds():
    q0 = 4**9
    r0 = F(255, 512)
    assert F(q0-1, 2*q0-1) >= r0
    assert r0 / 2 * (F(7, 32) - F(1, q0)) > F(1, 20)
    assert r0/2 - F(7, 128) > F(3, 16)
    assert r0/8 - F(2, q0) > F(3, 50) > F(7, 128)
    assert 1-F(1, q0**4)-F(1, 18) > F(15, 16)
    assert F(1, 20)*F(15, 16) - F(1, 32) == F(1, 64)
    assert (F(1, 16) - F(3, 64)) / F(3, 16) == F(1, 12) < F(15, 64)
    low = r0 / 2 * (F(7, 32) - F(1, q0))
    assert low * (1-F(1, q0)) * (1-F(1, q0**4)) > F(1, 19)
    assert 19 * 3 < 64 and 64**3 == q0
    assert F(2, 57) - F(1, 32) > F(1, 300)
    for q in range(q0, q0+32):
        # The inequalities themselves hold for any such integer.
        r = F(q-1, 2*q-1)
        a = 1-r
        p = r*a*F(7*q//32, q)
        z = F(1, q**4)
        g = 2*a*(F(1, q)-z)
        assert 2*(r+a*z) == 2*(1-r)-g
        # Bound the entropy h of the binary choice by 0 and 1/18.
        for h in (F(0), F(1, 18)):
            dp = 1-z-(1-F(1, q))*h
            dj = (1-z)*(1-h/4)
            assert F(15, 16) < dp <= dj <= 1
            need = (r/8-g-p*dj)/(r*a-p)
            assert 0 < need < F(1, 12) < dp/4
            assert g+p*dp-r/16 > F(1, 64)
            assert g+p*dj+(r*a-p)*need-r/16 == r/16
    print('coarser conditioning: event probability > 1/19, point shortfall > 1/300')
    print('field threshold', q0, 'all 32 rounding classes and both binary entropy bounds verified')



def middle():
    # Cardinality checks for uniform scalar starting zeros and their last-coordinate redraw.
    for q in (2, 3, 5, 7):
        zeros = [(a, b, c) for a, b, c in product(range(q), repeat=3) if a*b*c == 0]
        assert len(zeros) == 3*q*q-3*q+1
        redraw = Counter()
        for a, b, c in zeros:
            choices = range(q) if a*b == 0 else [0]
            for y in choices:
                redraw[a, b, y] += F(1, len(zeros)*len(choices))
        assert all(redraw[u] == F(1, len(zeros)) for u in zeros)
        assert sum(a != 0 and b != 0 for a, b, c in zeros) == (q-1)**2
        assert sum(a != 0 and b == 0 for a, b, c in zeros) == q*(q-1)
    # Uniform coefficient checks in the proof, followed by boundary rounding classes.
    assert F(130, 9)+F(1, 8) < 16
    assert 128 * F(1, 4)**2 > 6
    q0 = 2**32
    assert 1104*32 < q0
    for q in range(q0, q0+16):
        s = F(q*(q-1), 3*q*q-3*q+1)
        r = s*(1-F(1, q))
        p = s*s*F(3*(q-1)//16-128, q)
        assert F(1, 48)-F(16, q) < p < r/16-F(6, q)
        assert p*(1-F(1, q))*(1-F(6, q)) > F(1, 48)-F(23, q)
    print('middle step: uniform redraw over four primes, 16 rounding classes at threshold', q0)

if __name__ == '__main__':
    for prime in (2, 3, 5):
        small(prime)
    bounds()
    middle()
