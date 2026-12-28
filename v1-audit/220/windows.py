"""Exact spectral windows and conditional weights. Only displayed entropies use floats."""
from fractions import Fraction as Q
from math import comb, log2


def block():
    # Off a fixed index string the amplitudes are zero. Store an amplitude on
    # each flag as a multiple of its initial amplitude, avoiding square roots.
    m = n = 8
    prob = [Q((m-1)**(n-i.bit_count()), m**n) for i in range(1 << n)]
    assert sum(prob) == 1
    # Direct comparison with each of the two marginal spectral windows.
    a_mass = [v / 2**(m*(n-i.bit_count())) for i, v in enumerate(prob)]
    c_mass = [v / 2**(m*n) for v in prob]

    def mask(masses):
        mean = masses[1]  # Np=1, so one erasure gives the exact mean surprisal.
        return [int(mean / 2**(n//2) <= v <= mean*2**(n//2)) for v in masses]

    a, c = mask(a_mass), mask(c_mass)
    kept = [x*y for x, y in zip(a, c)]
    assert kept == a
    w = sum(t*q for t, q in zip(kept, prob))
    assert 0 < w < 1
    assert sum(q*(t-w)**2 for q, t in zip(prob, kept)) == w*(1-w)
    assert sum(q*(t-w) for q, t in zip(prob, kept)) == 0

    # a and c tests each square one reduced eigenvalue. Common scalars cancel.
    out = []
    for q, pa, pc, t in zip(prob, a, c, kept):
        ga, gc = q*pa*pc, q*pc
        scale = ga**2 * gc**2
        assert scale*w == w*(scale*t)
        out.append(q*(scale*t)**2)
        assert out[-1] == t*q**9
    print(f"all {len(prob)} flags: {sum(kept)} kept, w={w}, leakage={w*(1-w)}")


def interval(m, n):
    # log2(m-1) is strictly between lo and hi. For the chosen sizes
    # the entire interval gives exactly the same integer window.
    assert n % m == 0
    lo = Q(((m-1)**128).bit_length()-1, 128)
    hi = lo + Q(1, 128)
    assert hi < Q(m, 4)
    a = n // (2*(m-lo))
    b = n // (2*(m-hi))
    assert a == b
    return n//m-a, n//m+a


def entropy_shift(m, n):
    j0, j1 = interval(m, n)
    # Drop a common factor (m-1)^(9*(N-j1)) / m^(9N).
    totals = [(j, comb(n,j), (m-1)**(9*(j1-j))) for j in range(j0, j1+1)]
    z = sum(c*t for j, c, t in totals)
    ej = Q(sum(j*c*t for j, c, t in totals), z)
    assert 0 <= ej-j0 < Q(1, 10**10)
    # H(flags) = log2(z) - E log2(weight per flag).
    entropy = log2(z) - 9*float(j1-ej)*log2(m-1)
    h = log2(m)/m + (1-1/m)*log2(Q(m, m-1))
    shift = float(1-ej*m/n) + entropy/n - h
    print(f"m={m}, N={n}, j={j0}..{j1}, entropy change={shift:.8f} bits per copy")


if __name__ == "__main__":
    assert __debug__
    block()
    for m in (64, 2**20):
        for factor in (1, 2, 16, 256):
            entropy_shift(m, factor*m)
    assert 10**5*(5+12*Q(22, m)) < m
    assert 3*m*10**10 < (m-1)**9
