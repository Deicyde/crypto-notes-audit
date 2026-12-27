"""Finite cross-checks for the written argument. All numbers are exact."""
from fractions import Fraction as F
from itertools import product
from math import comb


def independent_bits():
    # One level, four root blocks. An ordinary pass starts an independent phase.
    # Couple the ordinary tests to four Bernoulli draws, even if truncated.
    a = F(1, 65536)
    cutoff = F(0)
    for bits in product((0, 1), repeat=4):
        used = 0
        while used < 2:
            try:
                used = bits.index(1, used) + 1
            except ValueError:
                break
        if used >= 2:
            cutoff += a ** sum(bits) * (1-a) ** (4-sum(bits))
    assert cutoff == 1-(1-a)**3
    print("P=L=h=1, worst error of filling in heavy:", cutoff)

    # Independent check of the conditional example in #97. Five named ones
    # occupy the first five positions of the heavy block by symmetry.
    mass = [[0, 0], [0, 0]]
    for j, k in product(range(5, 64), repeat=2):
        if j != k and j < 32 and not (16 <= k < 32):
            mass[int(k >= 32)][int(j >= 16)] += 1
    assert mass == [[110, 176], [352, 512]]
    # If j is in block 1 it is forced. If j is in block 2, a fresh
    # uniform 16-subset of 48 remaining positions must include it for A+j.
    best = lambda u, v: max(v, u + F(v, 3))
    tot = sum(map(sum, mass))
    paper = best(*(sum(c) for c in zip(*mass))) / F(tot)
    lean = sum(best(*row) for row in mass) / F(tot)
    assert (paper, lean) == (F(1037, 1725), F(1048, 1725))
    print("conditional best sink masses in units of 2^-16:", paper, lean)


def tilted():
    count = 0
    for r, b, L in product(range(1, 5), range(1, 9), range(1, 6)):
        n = r*b
        x = F(1, 4*L)
        z = 1/(1+x)
        for k in range(n+1):
            # First intersect a uniform b-subset with K. Then count fair mismatches.
            dist = [F(0)]*(b+1)
            for i in range(b+1):
                weight = F(comb(k, i)*comb(n-k, b-i), comb(n, b))
                for y in range(i+1):
                    dist[y] += weight*F(comb(i, y), 2**i)
            assert sum(dist) == 1
            moment = sum(w*z**y for y, w in enumerate(dist))
            assert moment <= (1-(1-z)*k/(2*n))**b
            for h in range(1, b+1):
                assert sum(dist[:h])*z**h <= moment
            count += 1
    print("exact hypergeometric/binomial moment cases:", count)


def schedule():
    cases = 0
    for L in range(1, 49):
        for j in range(L):
            P = 2**(L+j)
            for k in [16*L*P, 16*L*P+1, 16*L*P+2]:
                # Worst pass count, smallest active child, H=1.
                r = k//2+1
                blocks = (k+1)//2-(P-1)
                assert 4*r >= 16*L*(2*P)
                assert (8*L-1)*k <= 16*L*blocks
                child = F((8*L-1)*4*r*(L+j+1), 16*L)
                assert child >= 2*(1+F(1, 4*L))*r*(L+j)
                cases += 1
    print("smallest active children and last scheduled passes:", cases)
    slots = 0
    for P, T in product(range(1, 13), repeat=2):
        for d in range(1, P*T+1):
            p, r = divmod(d-1, T)
            r += 1
            assert p < P and p*T < d <= (p+1)*T
            for t in range(1, T+1):
                assert (p*T+t < d) == (t < r)
                assert (p*T+t <= d) == (t <= r)
            slots += 1
    print("one-based release slots:", slots)


def dimensions():
    print("log2 n | paper log2 T | same law | retuned | fourfold")
    for N in (64, 128, 256, 512, 1024, 2048):
        # Q=2^(N^2), so ln(n^3*(2Q+1)^2) < 3*N+2*(N^2+2).
        cap = 3*N+2*(N*N+2)
        n = 2**N
        h = 4*cap
        a = max(l for l in range(N+1) if 4*h*2**(8*l) <= n)
        b = max(l for l in range(N+1) if 4*h*2**(5*l) <= n)
        m = lambda l: 64*l*l*(64*l*cap)*2**(3*l)
        c = max(l for l in range(1, N+1) if m(l) <= n)
        assert m(c) <= n < m(c+1)
        tri = lambda l: l*(l-1)//2
        e = (4*a*a, 4*a*a+3*tri(a), b*b+3*tri(b), c*c+tri(c))
        assert all(0 < x < N*N for x in e)
        print(N, *e, sep=" | ")


if __name__ == "__main__":
    independent_bits()
    tilted()
    schedule()
    dimensions()
