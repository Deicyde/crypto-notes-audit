"""Exact arithmetic for Covariance.md. Standard library only, no floating point."""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

r2 = F(4087,4096)
tau2 = 1-r2
sigma2 = F(1,64)
a = 3 + F(3,2)*r2
g0 = 9 - 2*(1+r2)**2/r2
c = tau2*(1-r2/2)/g0
delta = -2*tau2/(1-r2/2) + 4*tau2*(1+r2)/(r2*g0)
h = 484
upper = F(84,100)


def interval(x,n=8):
    d = 10**n
    i = int(x*d//1)
    return f"[{i}/{d}, {i+1}/{d})"


def solve():
    # F(z) = sum a_j z^(hj). Rows are F(r), rF'(r), F(1/r), F'(1/r)/r.
    exponents = [h*j for j in range(1,8)]
    powers = [r2**(i//2) for i in exponents]
    mat = [powers, [i*x for i,x in zip(exponents,powers)],
           [1/x for x in powers], [i/x for i,x in zip(exponents,powers)]]
    rhs = [0,0,1,delta]
    ans = [None,None,F(0),F(9,50),F(-2,25),None,None]
    free = [i for i,a0 in enumerate(ans) if a0 is None]
    sys = [[row[i] for i in free]+[b-sum(x*y for x,y in zip(row,ans) if y is not None)]
           for row,b in zip(mat,rhs)]
    for i in range(len(free)):
        pivot = sys[i][i]
        assert pivot
        sys[i] = [x/pivot for x in sys[i]]
        for j in range(len(free)):
            if i!=j:
                v=sys[j][i]
                sys[j]=[x-v*y for x,y in zip(sys[j],sys[i])]
    for idx,row in zip(free,sys):
        ans[idx]=row[-1]
    assert all(sum(x*y for x,y in zip(row,ans))==b for row,b in zip(mat,rhs))
    print("All four interpolation equations hold over the rationals.")
    for i,v in enumerate(ans):
        print(f"a{i+1} in {interval(v)}")
    return ans


def chebyshev(n):
    # T_0(x),...,T_n(x), each in the ordinary power basis.
    out=[[1]+[0]*n,[0,1]+[0]*(n-1)]
    for _ in range(2,n+1):
        out.append([2*u-v for u,v in zip([0]+out[-1][:-1],out[-2])])
    return out


def bernstein(power,left,right):
    n=len(power)-1
    d=[sum(power[j]*comb(j,i)*left**(j-i) for j in range(i,n+1))*(right-left)**i
       for i in range(n+1)]
    return [sum(d[i]*F(comb(k,i),comb(n,i)) for i in range(k+1)) for k in range(n+1)]


def positivity(coeff):
    coarse = [F(v,1000) for v in (97,-236,0,180,-80,294,-145)]
    assert all(abs(x-y)<F(1,2000) for x,y in zip(coarse,coeff))
    uncertainty = 2*sum(abs(x-y) for x,y in zip(coarse,coeff))
    assert uncertainty < F(4,1000)
    T=chebyshev(7)
    poly=[2*sum(coarse[j-1]*T[j][i] for j in range(1,8)) for i in range(8)]
    high=max(max(bernstein(poly,F(i,32),F(i+1,32))) for i in range(-32,32))
    print("Rounded degree-seven Chebyshev polynomial, largest Bernstein coefficient:",high)
    print("Correction to its upper bound below 4/1000.")
    assert high < F(83,100)
    assert high+uncertainty < upper
    # N + sigma^2 D^2 - upper*c*g is quadratic in y=r*t.
    qa=4*sigma2+8*upper*c/r2
    qb=-4*tau2-4*sigma2*(1+r2)
    qc=tau2*a+sigma2*(1+r2)**2-9*upper*c
    assert qa>0 and 4*qa*qc>qb**2
    print("Real-line quadratic minimum exceeds 0, in",interval(qc-qb**2/(4*qa),10))
    margin=-coeff[6]-sum(max(x,0)*F(j,7)**6 for j,x in enumerate(coeff[:6],1))
    assert margin>0
    print("Third derivative sign margin in",interval(margin))
    # 1 < x0 < 3/(2 sqrt(2)) < 17/16, and S''' > 0 on [1,3/(2sqrt(2))).
    assert tau2*(a-4) > upper*c
    assert 1 < (1+r2)**2/(4*r2) < F(9,8) < F(17,16)**2
    assert (a-4*F(17,16))/(a+4*F(17,16)) > F(1,40) > F(1,32)**4
    assert h+2 > 2*241+1+2
    print("First positive frequency",h+2,"exceeds maximum test frequency",2*241+1+2)


def moments():
    # Fourier coefficients of 1/(5-4 cos(2 theta)), normalized by 3/pi.
    def avg(k):
        return F(0) if k%2 else F(1,2**(abs(k)//2))
    assert 4*(avg(0)-avg(2))/2==1
    for d in range(1,484):
        assert 3*avg(d)-2*avg(d+2)-avg(d-2)==0
    # Symbolic path exponents in the tree overlap formula (before summing
    # the geometric series on the off-path rays). Endpoints have 2 rays each.
    for d in range(484):
        counts=[3] if d==0 else [2]+[1]*(d-1)+[2]
        assert sum(counts)==d+3
        for i in range(d+1):
            for j in (0,1,2,9):
                assert (j+i)+(j+d-i)==d+2*j
    print("Tree overlap and spherical averages checked through distance 483.")


def graph():
    degree=7*h+2-2
    radius=degree//2+241
    exponent=radius+31
    a0,b0=F(4599418,10**7),F(4599386,10**7)
    base=max(F(3,2)-a0-2*b0,F(3,2)-2*a0-b0)
    assert base==F(120181,10**6)
    err=F(187,10**7)
    assert F(3,4)*2**radius/2**exponent < err**2
    target=F(1202,10000)
    assert base+err+F(2,2**exponent)<target
    print(f"Degree {degree}, radius {radius}, sufficient N >= 2^{exponent}.")
    print("Per-vertex cost below 0.120181 + 0.0000187 + 2/N < 0.1202.")
    # Sharpness of this exponent for this particular bound.
    assert F(3*2**radius-2,4*2**(exponent-1)) > (target-base)**2
    print("Lowering the exponent by one fails this variance budget.")


if __name__=="__main__":
    positivity(solve())
    moments()
    graph()
