"""Finite exact arithmetic for Radius.md. No imports outside the standard library."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def main():
    m = 241
    # f = sum f_j T_j, using small integer coefficients.
    f = [(5*m*m-j*j)*(3 if j == 0 else 4 if j == m else 6)
         for j in range(m+1)]
    # 2 f^2 = sum w_j T_j by the cosine product rule.
    w = [0]*(2*m+1)
    for i, a in enumerate(f):
        for j, b in enumerate(f):
            w[i+j] += a*b
            w[abs(i-j)] += a*b
    assert sum(w) == 2*sum(f)**2
    # 4 t f^2 = sum y_j T_j.
    y = [0]*(2*m+2)
    for i, a in enumerate(w):
        y[i+1] += a
        y[abs(i-1)] += a
    assert sum(y) == 4*sum(f)**2
    # Store moments of U_j and T_j divided by r for odd j.
    r2 = F(4087,4096)
    u = [3+F(1,64), F(6)]
    for j in range(2,2*m+2):
        u.append(F(3,2)*(j+3)*r2**(j//2)+u[j-2]/2)
    t = [u[0],u[1]/2]+[(a-b)/2 for a,b in zip(u[2:],u)]
    scale = 10**20
    lo = F(isqrt(r2.numerator*scale**2//r2.denominator),scale)
    hi = lo+F(1,scale)
    assert lo*lo < r2 < hi*hi

    def moment_range(coeff):
        even = sum(a*b for a,b in zip(t[::2],coeff[::2]))
        odd = sum(a*b for a,b in zip(t[1::2],coeff[1::2]))
        return sorted((even+lo*odd,even+hi*odd))

    d0,d1=moment_range(w)
    n0,n1=moment_range(y)
    assert d0 > 0 and n0 > 0
    low,high = n0/(2*d1),n1/(2*d0)
    assert F(999995637,10**9) < low <= high < F(999995639,10**9)
    print("Ideal weighted mean in (0.999995637, 0.999995639).")
    pi_lower = F(333,106)
    x = pi_lower/1063
    upper = 1-x*x/2+x**4/24
    assert low-upper > F(4,10**9)
    print("Ideal weighted mean exceeds cos(pi/1063) by more than 4e-9.")
    # At radius 818 the formula t Q f^2 needs integration through degree 2119.
    assert 2*818+2*m+1 == 2*1060-1
    assert 1060+3==1063
    print("The 1060-node quadrature rules out a covariance cutoff at distance 1636.")


if __name__=="__main__":
    main()
