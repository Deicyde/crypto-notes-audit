"""Integer and rational checks for Note 184. Requires Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

if not __debug__:
    raise SystemExit("Please run without -O to enable assertions.")


def check_changed_rows():
    # Toy q=2, b=1. Only the four changed tests are needed for the TV
    # calculation. This toy is too small for the degree tests.
    points = list(product(range(2), repeat=6))
    xlen = len(points)
    old, new = Counter(), Counter()
    for x, y in product(points, repeat=2):
        for j in range(3):
            z = (x[j],) + y[1:]
            old[(x, z) + (x,)*9] += 1
            new[(x,) + (z,)*10] += 1
        # y[:3] is unused. Counting it provides the same denominator.
        z = x[:3] + y[3:]
        t = x[:3] + tuple(a ^ b for a, b in zip(x[3:], y[3:]))
        old[(x, z, t) + (x,)*8] += 1
        new[(x, z) + (t,)*9] += 1
    for rows in old, new:
        for i in range(11):
            m = Counter()
            for row, count in rows.items():
                m[row[i]] += count
            assert m == Counter({x: 4*xlen for x in points})
    den = 8*xlen**2
    tv = Q(sum((new-old).values()), den)
    assert tv == (4-Q(1, 8)-Q(1, 32)-Q(2, 64))/8
    change = lambda r: r[0] != r[3]
    marker = lambda r: r[0] != r[3] and r[1] != r[3] and r[2] == r[3]
    mass = lambda rows, pred: Q(sum(w for r, w in rows.items() if pred(r)), den)
    assert mass(new, change)-mass(old, change) == tv
    assert mass(old, marker) == 0 and mass(new, marker) == (1-Q(1, 8))**2/8
    print(f"Toy changed rows: TV={tv}, marker={mass(new,marker)}, 11 uniform marginals.")


def check_sampler(j, b, a):
    ell = 2**j
    q = ell**2
    X, V = q**(6*b), q**(3*b)
    L = (ell-1)*2**a
    offsets = prod(q-i for i in range(1, 11))
    cases = [X**2]*3 + [X*V, X*(q-1), *((X*(L*q)**3*offsets,)*2), X]
    n = 8*prod(cases)
    m = 2**n.bit_length()  # number of fair-coin strings
    p = Q(n, m)
    assert m//2 < n < m and (m-n) % X == 0
    assert p == Q(ell-1, ell)**6 * Q(q-1, q) * Q(offsets, q**10)**2
    assert (m-n)//X + n//X == m//X
    assert Q(n//X + m-n, m) == 1-p+p/X
    # Illustrative curve sizes. The powers 2^a need not occur as a level.
    D = Q(1, 8)*(1 + Q(q-2, q-1))
    assert D == Q(1, 4)-Q(1, 8*(q-1)) and D.denominator == 8*(q-1)
    for vanish in (0, Q(1, V), Q(1, 2), 1):
        reject = D + vanish/8 if isinstance(vanish, Q) else D + Q(vanish, 8)
        assert (n*reject).denominator == 1
        assert reject.denominator % (q-1) == 0
        for fallback in (0, 1):
            after = p*reject + (1-p)*fallback
            assert after >= reject/2 and abs(after-reject) >= (1-p)*D
    if j == 23:
        assert 1-p > Q(715, 10**9)
        assert (1-p)*D*2**52 > 800_000_000
        assert p*(1-Q(1, V))**2/8 > Q(1, 9)
    return p, D


check_changed_rows()
for j in (23, 24, 32):
    results = {check_sampler(j, b, a) for b in (2, 3, 17) for a in (j, j+11, 3*j)}
    assert len(results) == 1
    p, D = results.pop()
    print(f"j={j}: fallback {float(1-p):.12g}, rejection shift at least {float((1-p)*D):.12g}.")
    if j == 23:
        print(f"Minimum shift in gap units: {int((1-p)*D*2**52):,} (rounded down).")
        print(f"One round uses {11*184} bit slots. A sufficient repetition count is 2^53, giving {11*184*2**53:,} slots.")

# The bounds are linear in eight nonnegative rejection rates with fixed
# total B. Test all vertices of the simplex sum(rates) <= 2^(-48).
r = Q(3, 2**21)
assert Q(1, 2**39) <= r*r and 1-44*r >= Q(7, 8)
qmin = 2**21
assert 1/Q(qmin-1) <= r <= Q(1, 2**9*11**3)
assert Q(5, 2**23) <= r <= Q(1, 4)
for i in range(9):  # i=8 is B=0
    rates = [Q(int(i == k), 2**47) for k in range(8)]
    c1, c2, c3, add, hom, d1, d4, van = rates
    B = sum(rates)
    assert B/8 <= Q(1, 2**50)
    cheap = Q(1760, 7) * B
    assert d1+22*c1 <= 22*B <= cheap
    assert (d4+220*(add+hom))/(1-Q(1, qmin)) <= cheap <= 256*B <= Q(1, 2**39) <= r*r
    delta = 20*B + 4*r
    assert max(c1+c1, c2+c1, c3+c1, 20*(add+hom)) + 4*r <= delta <= Q(1, 2**17)
    assert van + 5*delta <= Q(1, 2**47) + 5*Q(1, 2**17) < Q(1, 2)
assert Q(7, 8)**3 + Q(7, 8)-1 == Q(279, 512) > Q(1, 2) > Q(42, qmin)
print("All 9 branch-budget vertices, including zero, pass the strengthened 2^(-50) list threshold.")
