"""Note 185. Exact arithmetic and finite checks for the original graph recipes."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

K = 5610
alpha = F(22, 512)
g = F(1, 2**63)
loss = F(726, 2**80)
light = 1 + F(1, 2**96)
assert (1 + F(1, 2**98))**2 < light
assert 2 * 2806 < K**2 and 2806 * 2**98 <= 2**110


def gadget_constant(n, rhs):
    at_zero = sum(min(n-i, n+i) for i in range(n+1) if i % 2 != rhs)
    c = at_zero + F(n * (n-1), 8) - F(rhs, 2)
    assert c == F(3*n*n - n, 8) + rhs*F(n-1, 2)
    return c


def profile(bit):
    # Each term is (mixture numerator, original arity, right side).
    kinds = [(390, 4, 0), (33, 2, 1), (88, 2, 0), (1, 22, bit)]
    assert sum(f for f, _, _ in kinds) == 512
    c = sum(f * gadget_constant(255*n, a) for f, n, a in kinds) / 512
    P = F(sum(f * comb(255*n, 2) for f, n, _ in kinds), 4*512)
    return c, P


def involutions():
    # Freeze all the forms except their constant coefficients. Distinct
    # slots use disjoint banks. Check that toggling a column flips just
    # one selected label and preserves the XOR of all 255 replacements.
    same = list(combinations(range(1, 256), 2))
    different = [(u, v << 8) for u, v in product(range(1, 256), repeat=2)]
    for u, v in same + different:
        bit = (u ^ v) & -(u ^ v)
        assert bool(u & bit) != bool(v & bit)
    for i in range(8):
        assert sum((u >> i) & 1 for u in range(1, 256)) == 128
    print("corner pairs, same and different slots:", len(same), len(different))


def compare(label, threshold, lower, exponent):
    # A relative-error estimate z obeys (1-e)*OPT <= z <= (1+e)*OPT.
    e = F(1, 2**exponent)
    ratio = (1+e)/(1-e)
    assert lower > threshold * ratio > threshold * (1 + 2*e)
    # Positive surplus, rounded DOWN in units of one millionth of g.
    slack = (lower - ratio*threshold) / g
    print(f"{label}: e=2^-{exponent}, residual >= {slack * 10**6 // 1}/10^6 g")


if __name__ == "__main__":
    involutions()
    lo, P = profile(0)
    hi, P1 = profile(1)
    assert P == P1 == F(58529385, 512)
    assert 0 <= lo < hi == F(87857819, 256)
    print("mean constant range:", lo, "to", hi, "  quarter of mean pair count:", P)
    H0 = hi + alpha / 2
    H = H0 + g/8
    D0 = g - loss/2 - P*g/K**2
    D = D0 - g/8
    print("D0/g =", D0/g, " D/g =", D/g)
    assert 0 < D < D0 and H + D == H0 + D0 < K**2-1
    T0 = 2*K**2 + H0
    T = 2*K**2 + H
    assert 9*P < 2*K**2
    assert T + D < F(26, 10)*K**2
    assert F(26, 10)*K**2 < min(F(9, 16)*(2**110-1), F(90, 31)*K**2)
    compare("bisection and cubic, original", H, H + D, 83)
    compare("sparsest, original", T, (T+D)/light, 91)
    compare("sparsest, tightened threshold", T0, (T0+D0)/light, 90)
