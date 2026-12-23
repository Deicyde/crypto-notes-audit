"""Exact checks for the Note 154 perturbation audit. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import combinations
from math import comb


def central(v):
    # Successive A_{2t+1} on a common denominator 2^t.
    t = (v - 1) // 2
    numerator = coefficient = 1
    for s in range(1, t + 1):
        coefficient = coefficient * (4 * s - 2) // s
        numerator = 2 * numerator + coefficient
    return F(numerator, 1 << t)


def exact_tests():
    for v in range(3, 18):
        t = (v - 1) // 2
        mass = total = signed_error = slack = 0
        for j in range(1, v + 1, 2):
            # Sum over signs at a fixed syndrome with j negative coordinates.
            weight = sum((-1)**r * comb(j, r) * comb(v-j, i-r)
                         for i in range(t + 1) for r in range(i+1))
            s = (j - 1) // 2
            assert weight * comb(v-1, 2*s) == (-1)**s * comb(v-1, t) * comb(t, s)
            multiplicity = comb(v, j)
            total += multiplicity * weight
            mass += multiplicity * abs(weight)
            signed_error += multiplicity * weight * (-1)**s
            slack += multiplicity * weight * (j-1)
        assert slack == -total == -(1 << (v-1))
        assert mass == signed_error and F(mass, total) == central(v)
        assert mass**2 <= total**2 * (1 << (v-1))
    print("v=3..17: all odd syndrome weights, exact norm, sign and slack identities passed")

    # Independent direct check on K4, using all 64 assignments of the six edge bits.
    v = 4
    edges = list(combinations(range(v), 2))
    table = []
    for z in range(1 << len(edges)):
        syndrome = 1
        for i, (a, b) in enumerate(edges):
            if z >> i & 1:
                syndrome ^= (1 << a) | (1 << b)
        j = syndrome.bit_count()
        weight = sum((-1)**(syndrome & u).bit_count() for u in range(1 << v)
                     if u.bit_count() < 2)
        table.append((j, weight))
    for radius in [F(1, 8), F(1, 4), F(1, 2)]:
        vals = [(j-1 + radius * (-1)**((j-1)//2), w) for j, w in table]
        assert all(x > 0 for x, _ in vals)
        value = sum(x*w for x, w in vals) / len(table)
        assert value == -1 + radius * central(4)
        print(f"K4, 64 assignments: radius={radius}, extremal value={value}")


def walsh():
    for m in range(1, 8):
        size = 1 << m
        rows = [set([4*m]) | {4*i+j for i in range(m) if x >> i & 1 for j in range(2)}
                for x in range(size)]
        cols = []
        for y in range(size):
            pairs = [(4*m, 4*m+1)]
            for i in range(m):
                local = [(0, 2), (1, 3)] if y >> i & 1 else [(0, 1), (2, 3)]
                pairs.extend((4*i+a, 4*i+b) for a, b in local)
            cols.append(pairs)
        signs = []
        for x, u in enumerate(rows):
            c = [sum((a in u) != (b in u) for a, b in pairs) for pairs in cols]
            assert c == [1 + 2*(x & y).bit_count() for y in range(size)]
            signs.append([(-1)**((j-1)//2) for j in c])
        for x in range(size):
            for y in range(x + 1):
                assert sum(a*b for a,b in zip(signs[x], signs[y])) == size * (x == y)
    print("m=1..7: direct matching switches, crossing counts and Walsh orthogonality passed")


def ceil_log2(x):
    assert x >= 1
    return (x - 1).bit_length()


def full_parameters():
    q, d, h = 128, 8, F(7, 20)
    v = 2*q*q
    exponent = 64*d*(3*d+2)/h
    exp_ceiling = -(-exponent.numerator//exponent.denominator)
    L = (d+4)**2 << (d+4+exp_ceiling)
    n = v*(d+2*L)
    assert exp_ceiling == 38035 and v == 32768
    k = d * (h*v//(16*d))
    t = max(1, v//8)
    assert k == 712 and 2*k <= h*t
    rank_floor_log = 2*v - ceil_log2(2*n)
    assert 2*n << rank_floor_log <= (1 << (2*v)) < 2*n << (rank_floor_log+1)
    m = v*((L-1)//2)
    assert 5*m >= n and n % 2 == 0
    norm = central(v)
    old = v//2 + 1
    e = ceil_log2(-(-norm.numerator//norm.denominator)) + 1
    assert (1 << (e-2)) < norm <= (1 << (e-1))
    B = coefficient = 1
    for s in range(1, t+1):
        coefficient = coefficient * (v+1-s)//s
        B += coefficient
    new = 1 + (ceil_log2(B)+1)//2
    assert 1 << (2*(new-2)) < B <= 1 << (2*(new-1))
    print(f"q={q} v={v} d={d} h={h} L=144*2^{d+4+exp_ceiling} k={k} t={t}")
    print(f"floor(log2 n)={n.bit_length()-1} floor(log2(4^v/(2n)))={rank_floor_log}")
    print(f"half-margin dyadic radii: printed=2^-{old} exact_original=2^-{e} truncated_Cauchy=2^-{new}")
    print(f"truncated-vs-printed certified radius gain=2^{old-new}; 5m >= n passed")


if __name__ == "__main__":
    exact_tests()
    walsh()
    full_parameters()
