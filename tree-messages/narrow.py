"""Exact finite checks for Narrow.md. Run with python3 -B narrow.py."""
from fractions import Fraction as F
from math import factorial
from covariance import r2, tau2, a, c, delta, sigma2, interval

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Powers of z, with integer coefficients in trillionths. The four indicated
# entries are corrected below by solving the exact interpolation equations.
entries = {
    486:69325420158, 494:-43858789884, 502:-18115726912, 526:-10458131905,
    558:-3350846214, 596:548416844, 618:655183898, 640:213037046,
    666:4589222210, 692:1464129837, 778:-3425427288, 842:-364503753,
    908:30646118, 942:1615597332, 978:6455919422, 1012:-9786605204,
    1048:-1608382724, 1156:8377748140, 1192:3673540497, 1226:-608960494,
    1262:-6665091599, 1394:34070073, 1426:3344509, 1646:2331297089,
    1678:844950868, 1690:3607750653, 1710:46413737672, 1718:-51573521659,
}
scale = 10**12
free = (486,778,1262,1718)


def solve():
    assert all(e%2==0 for e in entries)
    assert min(entries)==486 and max(entries)==1718
    powers = {e:r2**(e//2) for e in entries}
    columns = {e:(p,e*p,1/p,e/p) for e,p in powers.items()}
    rhs = (0,0,1/r2-1,(1/r2-1)*delta+2/r2)
    sol = {e:F(v,scale) for e,v in entries.items() if e not in free}
    system = [[columns[e][i] for e in free]+[b-sum(columns[e][i]*v for e,v in sol.items())]
              for i,b in enumerate(rhs)]
    for i in range(4):
        pivot=system[i][i]
        assert pivot
        system[i]=[v/pivot for v in system[i]]
        for j in range(4):
            if i!=j:
                row=system[j]
                system[j]=[u-row[i]*v for u,v in zip(row,system[i])]
    for j,e in enumerate(free):
        sol[e]=system[j][-1]
    for i,b in enumerate(rhs):
        assert sum(columns[e][i]*v for e,v in sol.items())==b
    error=sum((e-1)*abs(sol[e]-F(v,scale)) for e,v in entries.items())
    assert error < F(1,10**6)
    print("All four exact interpolation equations hold. Uniform rounding error below 1e-6.")
    margin=-sol[1718]-sum(max(0,v)*F(e-1,1717)**7 for e,v in sol.items() if e!=1718)
    assert margin>F(9,10**6)
    assert sum(abs(v) for v in sol.values()) < F(301,1000)
    print("Derivative margin",interval(margin,9),"and sum of absolute coefficients below 0.301.")
    return sol


def quadratics():
    # Uniform lower bound 0.84 for (N + sigma^2 D^2)/(cg), with y=rt.
    u=F(84,100)
    qa=4*sigma2+8*u*c/r2
    qb=-4*tau2-4*sigma2*(1+r2)
    qc=tau2*a+sigma2*(1+r2)**2-9*u*c
    assert qa>0 and 4*qa*qc>qb**2
    # On [0,1], lower bound 0.999 - 8(1-t) for N/(cg), variable y=1-t.
    rl,rh=F(9989007,10**7),F(9989008,10**7)
    assert rl**2 < r2 < rh**2
    b=F(999,1000)
    qa=(128+8*b-64)*c
    qb=4*tau2*rl-(16*b-8)*c
    qc=tau2*(a-4*rh)-b*c
    assert qa>0 and 4*qa*qc>qb**2
    print("Both quadratic lower bounds have positive minima.")


# Trig samples are fixed-point integers with denominator DEN, rounded downward
# after complex multiplication. Each base rotation is computed by Taylor's
# theorem, not by a floating-point trigonometric library.
DEN=10**30
M=100000
K=38000


def rotation(n):
    x=F(n,M)
    assert 0 < x < F(1,50)
    assert x**16*DEN < factorial(16)
    u=sum((-1)**(i//2)*x**i/factorial(i) for i in range(0,16,2))
    v=sum((-1)**(i//2)*x**i/factorial(i) for i in range(1,16,2))
    return int(u*DEN),int(v*DEN)


def grid():
    # 0.38 <= theta <= pi/2 is handled by the global 0.84 bound.
    t=F(K,M)
    assert t==F(38,100) and F(301,1000)<F(84,100)*(t-t**3/6)
    # For the rounded polynomial, the bound on the second derivative with
    # respect to theta follows from the sum of squared frequencies in U.
    B=sum(abs(v)*(e-1)*((e-1)**2-1) for e,v in entries.items())/(3*F(scale))
    assert B<200000000
    assert B/(8*M*M)<F(1,400)
    # Complex rotation error at each step <= 10/DEN, since induction bounds
    # current norm by 2 and base rotation error by 3/DEN.
    assert K*10 < DEN and DEN>10**29
    assert sum(abs(v) for v in entries.values())<scale
    # The sine error is under 1e-23, so all the quotients are within 1e-10:
    # both true and computed denominators exceed 1e-6 at positive grid steps.
    assert K*10*10**23 < DEN
    assert F(1,M)-F(1,6*M**3)>F(2,10**6)
    assert 10**6*(1+2*10**6)<10**13
    def sequence(n):
        c0,s0=rotation(n)
        C,S=DEN,0
        for _ in range(K):
            C,S=(c0*C-s0*S)//DEN,(s0*C+c0*S)//DEN
            yield S

    # Linear interpolation for max(0.84,0.999-4 theta^2) incurs <=4/M
    # by the elementary Lipschitz bound on [0,0.38].
    assert F(1,400)+F(4,M)+F(1,10**6)+F(1,10**10) < F(5,1000)
    # The values below are bounded by the envelope minus 0.005.
    assert sum(v*(e-1) for e,v in entries.items())*1000 < 994*scale
    columns=[sequence(e-1) for e in entries]
    weights=tuple(entries.values())
    for i,(sine,*vals) in enumerate(zip(sequence(1),*columns),1):
        assert sine*10**6>DEN
        upper=max(835*M*M,994*M*M-4000*i*i)
        lhs=sum(v*w for v,w in zip(vals,weights))
        assert 1000*M*M*lhs < upper*scale*sine, i
    assert i==K
    print("38001 fixed-point samples pass with 0.005 margin before the error budget.")


def graph():
    degree=max(entries)-2
    assert degree==1716
    field=degree//2
    radius=field+241
    N=2**(radius+31)
    assert 100*field < 105*819
    err=F(187,10**7)
    assert F(3*2**radius-2,4*N)<err**2
    assert F(120181,10**6)+err+F(2,N)<F(1202,10000)
    print(f"Field radius {field}. Rule radius {radius}. Sufficient N >= 2^{radius+31}.")


if __name__=="__main__":
    solve()
    quadratics()
    grid()
    graph()
