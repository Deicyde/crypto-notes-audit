"""Finite and analytic arithmetic for Exponent.md. All comparisons are exact."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O.")


def packet(d, a):
    """Bound the d-fold multiplication rank in an extension of degree a=2^ell."""
    assert a > 0 and a & (a-1) == 0
    terms = 1
    for j in range(a.bit_length()-1):
        q = 1 << (1 << j)
        groups, last = divmod(d, q)
        terms *= (q+1)**groups * (last+1)
    return terms


def finite():
    rows = {}
    worst = F(0)
    for d in range(2, 64):
        s = 2**d
        R = 4*d*d*s
        B = 2*R**(d-1)
        c = (B-1).bit_length()
        assert 2**(c-1) < B <= 2**c and c <= 2*(d+1)**2
        # Numeric checks of the symbolic entropy argument.
        inflation = F(R-1, R-1-d*d)
        loss = s*(inflation-1)
        assert loss <= F(1, 3)
        ratio = d*(s-1)*inflation/(1-loss)
        assert ratio <= F(4*d*s, 3)
        D = d*(c-1)+1
        a = next(a for a in (8,16,32) if D <= (1 << a) - (1 << (a//2)))
        n = (D+a-1)//a
        assert (n-1)*a < D <= n*a <= (1 << a) - (1 << (a//2))
        mu = n*packet(d,a)
        fraction = F(4*d*s*mu, 3*16**(d+1))
        assert fraction < 1
        rows.setdefault(a, []).append((fraction,d,c,D,n,mu))
        worst = max(worst, fraction)
    for a, group in rows.items():
        frac,d,c,D,n,mu = max(group)
        print(f"a={a}, d={group[0][1]}..{group[-1][1]}, largest ratio {frac} at d={d}")
        print(f"  c={c}, D={D}, orbits={n}, tower terms={packet(d,a)}, total={mu}")
    print("All 62 cases passed. Maximum ratio to 16^k:",worst)


def log_bounds(t):
    # ln((1+t)/(1-t)) via the positive series for 2*atanh(t).
    assert 0 < t < 1
    n = 12
    lower = sum(2*t**(2*i+1)/(2*i+1) for i in range(n))
    return lower, lower + 2*t**(2*n+1)/((2*n+1)*(1-t*t))


def exponent():
    ln2_lo = log_bounds(F(1,3))[0]
    upper = F(0)
    for j in range(5):
        e = 2**j
        q = 2**e
        ln_hi = log_bounds(F(1,2*q+1))[1]
        upper += (e + ln_hi/ln2_lo)/q
    upper += F(66,2**32)
    assert upper < F(1659946,10**6)
    print("The infinite sum of tower slopes is < 1.659946.")
    print("Certified millionth ceiling:",-(-upper * 10**6 // 1))
    # Dyadic induction starts at t=6. Its linear factor grows by less than 2.
    f = lambda t: 5+10*(t+1)
    assert 3*f(6) < 4*2**6
    print("Dyadic induction starts at",f(6),"<",F(4*2**6,3))


def small_products():
    # A finite sanity check for one quadratic step in F4=F2[u]/(u^2+u+1).
    def multiply(x,y):
        a,b=x
        c,d=y
        return (a*c+b*d)%2,(a*d+b*c+b*d)%2

    def packet2(x,y):
        l0=x[0]*y[0]
        l1=(x[0]^x[1])*(y[0]^y[1])
        top=x[1]*y[1]
        return (l0+top)%2,(l1+l0)%2

    field=list(product(range(2), repeat=2))
    for xs in product(field, repeat=6):
        z=w=(1,0)
        for x in xs:
            z=multiply(z,x)
        for i in range(0,6,2):
            w=multiply(w,packet2(xs[i],xs[i+1]))
        assert z==w
    print("Checked all 4096 six-factor products in F4 with three two-factor packets.")


if __name__=="__main__":
    finite()
    exponent()
    small_products()
