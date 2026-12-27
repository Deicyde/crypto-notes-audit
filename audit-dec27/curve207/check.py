"""Direct weighted binomial averages and independent checks of the finite Fourier formulas."""
from decimal import Decimal as R, getcontext
from functools import lru_cache
from itertools import product

getcontext().prec = 104
ONE = R(1)
ZERO = R(0)

def atan_inv(n):
    return sum(R((-1)**k) / ((2*k+1)*n**(2*k+1)) for k in range(96))

PI = 16*atan_inv(5) - 4*atan_inv(239)

@lru_cache(None)
def root(t, d):
    """exp(i*pi*t/d). Taylor series reduced to angles in [-pi,pi)."""
    y = PI*((t+d) % (2*d)-d)/d
    c, s = ONE, y
    u, v = c, s
    for h in range(1, 94):
        u *= -y*y/((2*h-1)*(2*h))
        v *= -y*y/((2*h+1)*(2*h))
        c, s = c+u, s+v
    return (c, s)

def mul(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c

def scale(a, z):
    return a*z[0], a*z[1]

def plus(z, w):
    return z[0]+w[0], z[1]+w[1]

def norm(z):
    return (z[0]**2+z[1]**2).sqrt()

def total(zs):
    z = (ZERO, ZERO)
    for w in zs:
        z = plus(z, w)
    return z

def folded(n,D,j,t):
    """Sum over the n+1 weights, no Fourier expansion. Here t=tan(pi*delta)."""
    m = D//2
    left = [(ONE, ZERO)]
    right = [(ONE, ZERO)]
    for _ in range(n):
        left.append(mul(left[-1],(ONE,t)))
        right.append(mul(right[-1],(ONE,-t)))
    terms = [(ZERO,ZERO)]*m
    b = 1
    for w in range(n+1):
        k = j*w % m
        z = mul(root(2*k,D),mul(left[w],right[n-w]))
        terms[k] = plus(terms[k],scale(R(b)/2**n,z))
        b = (b*(n-w))//(w+1)
    return terms

def direct(n,D,j,t):
    m = D//2
    terms = folded(n,D,j,t)
    return [mul(root(-(2*s+m-1),D),total(scale(1 if k>=s else -1,z)
                  for k,z in enumerate(terms))) for s in range(m)]

def harmonic(n,D,j,t):
    m = D//2
    r = pow(j,-1,m)
    terms = []
    for k in range(1-m//2,m//2+1):
        l = k*r
        c, s = root(k,m)
        a = (1 if l%2==0 else -1)/(m*root(1-2*l,D)[1])
        terms.append((k,a*(c-t*s)**n))
    return [total(scale(a,root(k*(n-r*(2*s+m-1)),m)) for k,a in terms) for s in range(m)]

def close(z,w,eps=R('1e-85')):
    assert norm(plus(z,scale(-1,w))) < eps, (z,w)

def compare(n,D,j,t):
    zs = direct(n,D,j,t)
    ws = harmonic(n,D,j,t)
    for z,w in zip(zs,ws):
        close(z,w)
    return max(map(norm,zs))

def grid():
    cases = cells = 0
    for D in [8,16]:
        m = D//2
        for j in range(1,m,2):
            prev = ONE
            for n in range(1,21):
                parts = folded(n,D,j,ZERO)
                z = max(norm(total(scale(e,p) for e,p in zip(signs,parts)))
                        for signs in product((-1,1),repeat=m))
                y = compare(n,D,j,ZERO)
                assert abs(y-z)<R('1e-85') and y<prev
                prev = y
                cases += 1
                cells += 2**m
    print(f'Grid: {cases} steps, {cells} folded sign patterns, strict drop and optimality of shifted digits confirmed numerically')

def tuned():
    for D in (8,16,32):
        m = D//2
        q, u = root(1,m)
        c = ONE/(m*root(1,D)[1])
        r = m//2-1
        j = pow(r,-1,m)
        a = ONE/(m*root(2*r-1,D)[1])
        b = ONE/(m*root(2*r+1,D)[1])
        minimum = min(ONE/(m*m*root(2*h-1,D)[1]*root(2*h+1,D)[1])
                      for h in range(1,m,2))
        assert abs(a*b-minimum)<R('1e-90')
        assert abs(a*b-ONE/(m*m*(q*q-root(1,D)[1]**2)))<R('1e-90')
        for n in (m*m*4,m*m*4+1):
            v = (a**(ONE/n)-b**(ONE/n))/(a**(ONE/n)+b**(ONE/n))
            t = v*q/u
            assert 0 < t < root(1,2*D)[1]/root(1,2*D)[0]
            assert abs(a*(q-t*u)**n-b*(q+t*u)**n) < R('1e-90')
            y = compare(n,D,j,t)
            z = compare(n,D,1,ZERO)
            target = 2*a*b/c * (1 if n%2 else q*q)
            base = (c-ONE/(m*root(3,D)[1])) * (1 if n%2 else q)
            ratio = (y-c)/q**(2*n)/target
            check = (z-c)/q**n/base
            assert abs(ratio-1) < R('0.005') and abs(check-1) < R('1e-6')
            print(f'D={D}, n={n}, j={j}: tuned gap / leading term {ratio:.9f}, grid gap / leading term {check:.9f}')

if __name__ == '__main__':
    grid()
    tuned()
