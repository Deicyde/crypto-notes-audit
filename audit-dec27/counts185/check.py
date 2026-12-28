"""Independent integer counts for the projection instance. No graph enumeration."""
from fractions import Fraction
from itertools import product
from math import comb


def paper(q, helper):
    # Count values summing to 1 with precisely r nonzero coordinates.
    fixed_support = [0]
    for r in range(1, 5):
        fixed_support.append(q**(r-1) - sum(comb(r, k)*fixed_support[k] for k in range(r)))
    def choices(allowed):
        return [(bits, fixed_support[bits.bit_count()]) for bits in range(1, 16) if bits & ~allowed == 0]

    # Input i = bit 0. Inclusion-exclusion on zero factors of X_i Y_p Z_i.
    total = 0
    for zeros in range(1, 8):
        allowed = [15 ^ ((1 << j) if zeros >> k & 1 else 0)
                   for k, j in enumerate((0, helper, 0))]
        average = 1 if zeros == 7 else allowed.index(15)
        last = allowed.pop(average)
        subtotal = 0
        for (x, nx), (y, ny) in product(*map(choices, allowed)):
            common = x & y & last
            assert common != last
            # Last block has sum 1. Its weighted sum on common must be 0.
            subtotal += nx * ny * q**(last.bit_count()-1-int(bool(common)))
        total += subtotal * (1 if zeros.bit_count() % 2 else -1)
    return (q-1) * total


def formal(q):
    # Independent coordinates in order (i,b,c) in each of X,Y,Z.
    total = 0
    for bits in product((0, 1), repeat=9):
        i,b,c,d,e,f,g,h,j = bits
        if i*d*g or i*e*j or b*e*h != c*f*j:
            continue
        nz = sum(bits)
        if b*e*h:
            # Both nonzero products must equal a common trace-zero value.
            total += (q//2-1) * (q-1)**(nz-2)
        else:
            total += (q-1)**nz
    return (q-1)*total


def gadget(n, a):
    indices = [i for i in range(n+1) if i % 2 != a]
    return len(indices), 8*sum(n-i for i in indices) + 2*comb(n,2) - 4*a


def histogram(q, f, copies):
    # A common multiple for this marginal count only. This is not an assertion
    # that a full graph with this many rows comes from the source generation.
    M = 8*q**10*copies
    u = (4*q**10 + 4*q**9 + f)*copies
    assert 0 <= u <= M
    rows = [(510, 0, 88*M), (510, 1, 33*M), (1020, 0, 390*M),
            (5610, 0, M-u), (5610, 1, u)]
    hist = {}
    base8 = 88*M
    for n, a, count in rows:
        vertices, cost8 = G[n,a]
        hist[2*n] = hist.get(2*n,0) + count*vertices
        base8 += count*cost8
    assert hist[2040] == 390*510*M
    assert hist[11220] == 2805*M + u
    assert base8 == 4*(335692444*M + 5609*hist[11220])
    numerator = 2**54*base8 + M
    assert numerator // 2**57 == int(Fraction(base8, 8)+Fraction(512*M, 2**66))
    H = 3 * 18 * 2**110 * 512*M
    assert Fraction(4*(2**57*(2*5610**2*512*M)+numerator), 2**57*H**2) == (
        2*5610**2*512*M + Fraction(base8,8) + Fraction(512*M,2**66)) / (H//2)**2
    return Fraction(hist[11220],hist[2040])


G = {(n,a): gadget(n,a) for n in (510,1020,5610) for a in range(2)}
prior = None
for j in range(3, 162):
    q = 4**j
    P = paper(q,1)
    assert P == paper(q,2) == paper(q,3)
    L = formal(q)
    assert 2*L <= (q-1)*(q**7+42*q**6)
    assert L < (q-1)*q**7 <= P < 4*q**9
    first, second = histogram(q,P,1), histogram(q,L,3*j+1)
    assert second < first
    if prior is not None:
        assert first < prior
    prior = second
print("159 field powers from 4^3 through 4^161. All helpers and both integer event bounds verified.")
print("Ratios strictly interleave. Both threshold formulas match direct gadget counts at every tested scale.")
