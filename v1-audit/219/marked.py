"""Check sharp partition inequalities by integer arithmetic and exact rational bounds."""
from fractions import Fraction as F
from itertools import product
from math import prod

bits = (1, 2, 4, 8)
down = []
for mask in range(1, 1 << 16, 2):
    faces = frozenset(s for s in range(16) if mask >> s & 1)
    if all(s ^ i in faces for s in faces for i in bits if s & i):
        down.append(faces)
assert len(down) == 167


def weights(v):
    return [prod(y for i, y in zip(bits, v) if s & i) for s in range(16)]


def link(k, i, wt):
    return sum(wt[s ^ i] for s in k if s & i)


def profile():
    count = ties = 0
    # Up to relabeling this includes overlapping, disjoint and vanishing marks.
    for mu in product(range(3), repeat=4):
        m = weights(mu)
        for sigma in [(0,)*4, (1, 1, 0, 0), (3, 0, 1, 2), (1, 1, 1, 1)]:
            s = weights(sigma)
            w = weights([x+y for x, y in zip(mu, sigma)])
            for k in down:
                active = sum(i for i in bits if i in k and m[i])
                z = sum(w[t] for t in k)
                rhs = sum(m[t] for t in k)**z
                lhs = prod((1+y)**((1+y)*link(k, i, w)) for y, i in zip(mu, bits))
                # Every positive background face freely extends by the active marks.
                sharp = all(not active & t and (active | t) in k for t in k if s[t])
                assert lhs <= rhs and (lhs == rhs) == sharp
                count += 1
                ties += sharp
    print('marked inequalities', count, 'equalities', ties)


def pairs():
    count = ties = 0
    for v in [(1,)*4, (0, 1, 2, 3), (3, 0, 0, 1), (0,)*4]:
        wt = weights(v)
        full = sum(wt)
        table = {}
        for k in down:
            z = sum(wt[t] for t in k)
            gaps = [sum(wt[t] for t in k if not t & i and t | i not in k) for i in bits]
            assert all(g == z - (1+w)*link(k, i, wt) for g, i, w in zip(gaps, bits, v))
            table[k] = (z, gaps)
        for a, b in product(down, repeat=2):
            az, ag = table[a]
            bz, bg = table[b]
            excess = table[a & b][0]*full - az*bz
            best = max(x*y*w for x, y, w in zip(ag, bg, v))
            assert excess >= best and (excess == 0) == (best == 0)
            count += 1
            ties += excess == 0
    print('intersection inequalities', count, 'equalities', ties)


def window():
    # Rational enclosures. ell = 27 log 2, using the series for 2 atanh(1/3).
    r, d, a = 8, 2**383, 2**25
    assert 6*(r-1)**2 < 384 == 6*r*r and a == 64*r*4**r
    rho, delta = F(1, a), F(1, 8*a)
    lo = 54*sum(F(1, (2*j+1)*3**(2*j+1)) for j in range(4))
    assert 18 < lo < lo + F(54*9, 9*8*3**9) < 19
    q0, q1 = 2**51, 2**52
    assert q0**r < 2*d*a*18 < 2*d*a*19 < q1**r
    t = (2**(6*r+49)*r**6)**(5*r)*d**5
    n, m = 2*t+2, d//2
    u, rem = divmod(t, m)
    assert not rem and m+2 <= d and 3*t > n
    b0, b1 = F(d, 16*a*q1*n), F(d, 16*a*q0*n)
    h1 = F(q1**(r-1), n)
    p1 = 256*r*5*r*19*q1*a**3
    width = t//(2*p1+2)
    assert p1 < 2**149 and width > F(t, 2**151)
    assert b0*n == 2**302 and b1*n == 2**303
    assert width*b0 > 2**148 and u*h1 < 1
    assert u*b1 + b1**2 < delta and 2*b1 + b1**2 < delta
    assert t - 4*rho*n > F(n, 4) and F(n, 16) > rho*n
    assert m*u*b0/(1+u*b1) > 2
    print('first window r', r, 'dimension bits', d.bit_length(), 'length bits', t.bit_length(),
          'tag mass > 2^148, data mean > 2')

    # Direct enumeration of a reduced example at unit weight.
    # Test the unrestricted container inequality with delta=3/4.
    A, pair, tags = 63, 3 << 6, 31 << 8
    regular = {x for x in range(1 << 13) if (x & pair).bit_count() <= 1
               and (x & tags).bit_count() <= 1}
    faces = regular | {pair}
    g = sum(1 << j for j in range(13) if 4*sum(1 for x in faces if x >> j & 1) > len(faces))
    assert g == A | pair
    inside = {x for x in faces if x & g == x}
    mean = lambda k: F(sum((x & g).bit_count() for x in k), len(k))
    assert mean(faces) > mean(inside)
    print('unit-weight model', len(faces), 'faces, marked mean', mean(faces),
          'after deleting outside weights', mean(inside))


if __name__ == '__main__':
    profile()
    pairs()
    window()
