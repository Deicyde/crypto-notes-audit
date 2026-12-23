"""Rational spot checks of the simultaneous-error polynomial for Note 154."""
from fractions import Fraction as F
from math import comb, isqrt


def cheb(m, u, v):
    """v^m T_m(u/v), using the integer Chebyshev recurrence."""
    x, y = 1, u
    for _ in range(1, m):
        x, y = y, 2*u*y-v*v*x
    return y if m else x


def setup(n, k):
    stages = []
    a = k
    while a < n:
        m = isqrt((4*k*k*n-1)//a)+1
        assert (m-1)**2 * a < 4*k*k*n <= m*m*a
        stages.append((a, m))
        a *= 2
    degree = k + sum(m for a,m in stages)
    assert degree**2 < 144*n*k
    return stages, degree


def q(n, k, stages, u, den):
    # t=u/den. Retain a single rational until all filters have been multiplied.
    top = bottom = 1
    for r in range(1, k+1):
        top *= den*r-u
        bottom *= den*r
    for a,m in stages:
        v = (n-a)*den
        top *= cheb(m, (n+a)*den-2*u, v)
        bottom *= cheb(m, (n+a)*den, v)
    return F(top, bottom)


def test(n, bits):
    # theta=2^(-bits), k=ceil(log2(n/theta)).
    k = (n-1).bit_length()+bits
    assert 1 <= k < n
    stages, degree = setup(n,k)
    worst = F(0)
    for u in range(-4, 4*(n-1)+1):
        value = q(n,k,stages,u,4)
        if u <= 0:
            assert value >= 1
        if u >= 0:
            assert abs(value) <= 1
        t = F(u,4)
        transformed = t*(1-value*value)
        assert transformed >= 0
        if u % 4 == 0 and u >= 0:
            if u <= 4*k:
                assert transformed == t
            error = abs(t-transformed)
            worst = max(worst, error)
            assert error <= F(1, 1 << bits)
    assert worst > 0
    certified = (worst.denominator//worst.numerator).bit_length()-1
    print(f"n={n}, theta=2^-{bits}, k={k}, degree(q)={degree}, grid max error <= 2^-{certified}")


if __name__ == "__main__":
    for n,bits in [(16,3), (32,5), (64,10), (100,17), (128,2), (192,23)]:
        test(n,bits)
    # Count the multilinear feature bound on a finite case where it improves on 2^n.
    n, bits = 1 << 17, 8
    k = (n-1).bit_length()+bits
    _, degree = setup(n, k)
    D = 2*degree+1
    assert 2*D < n
    dimension = term = 1
    for i in range(1,D+1):
        term = term*(n+1-i)//i
        dimension += term
    assert term == comb(n,D)
    print(f"n={n}, theta=2^-{bits}, D={D}, feature dimension < 2^{dimension.bit_length()}")
