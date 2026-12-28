"""Note 181. Tuples record the 12, 23, 13 entries of a unitriangular matrix."""
from math import gcd
from itertools import product
from collections import Counter


def mul(P, Q):
    a,b,d = P
    x,y,z = Q
    return a+x, b+y, d+z+a*y


def inv(P):
    a,b,d = P
    return -a, -b, a*b-d


def power(P, m):
    a,b,d = P
    return a*m, b*m, d*m + m*(m-1)//2*a*b


def filt(R, S):
    def good(U, V):
        H = mul(U,V)
        return (bool(H[2]) or not (H[0]*H[1] or U[2] or V[2] or U[0]*V[1])) and all(
            not (U[i] or V[i]) or H[i] for i in [0,1])
    return good(R,S) and good(S,R)


def tests(a,b,d,k):
    A = (a,b,d)
    B = (a,b,d+k)
    g = gcd(a,b)
    if k%g:
        return 'no integral solution'
    x = next(x for x in range(a//g) if (k+b*x)%a == 0)
    y = (k+b*x)//a
    R = (x,y,0)
    S = mul(inv(R),A)
    assert mul(R,S)==A and mul(S,R)==B
    assert filt(R,S)==bool(d)
    assert filt(R,mul(S,A))
    L = (y+b-1)//b
    # A one-step factorization may require a non-minimal x.
    starts = [(i,j) for i in range(a+1) for j in range(b+1)
              if a*j-b*i==k and d>=i*(b-j)]
    steps = starts[:1] or [(0,b)]*max(1,L-1) + [(x,y-(L-1)*b)]
    if L==1 and not starts:
        steps = [(0,y),(x,0)]
    current = A
    whole = back = (0,0,0)
    for i,j in steps:
        T = (i,j,0)
        U = (a-i,b-j,current[2]-i*(b-j))
        assert min(T+U)>=0 and mul(T,U)==current
        current = mul(U,T)
        whole,back = mul(whole,T),mul(U,back)
    lag = len(steps)
    assert current==B and mul(whole,back)==power(A,lag)
    assert mul(back,whole)==power(B,lag)
    # Independent lag test using the upper corner in R S = A^m.
    for m in range(1,lag+1):
        feasible = any(a*j-b*i==k and i*(m*b-j)<=power(A,m)[2]
                       for i in range(a*m+1) for j in range(b*m+1))
        assert feasible == (m==lag)
    # Every integer in both total displacement intervals can be attained.
    radius = (lag+1)//2
    for r in range(radius+1):
        allowed = any(b*u-a*v==k for u in range(-r*a,r*a+1)
                      for v in range(-r*b,r*b+1))
        assert allowed == (r==radius)
    if L==1 and lag==2:
        return 'extra corner step'
    if (k+2*a*b-1)//(2*a*b)<radius:
        return 'radius exceeds word bound'
    return 'other conjugate pair'


def fork(d,k):
    A, B, R = (1,0,d), (1,0,d+k), (0,k,0)
    for m in range(1,8):
        S = mul(inv(R),power(A,m))
        assert mul(R,S)==power(A,m) and mul(S,R)==power(B,m)
        assert not filt(R,S)
    for r in range(30):
        n = 2*r*(1+d)+1
        assert sum(power(B,n))>sum(power(A,n+2*r))


if __name__ == '__main__':
    assert __debug__
    C = Counter(tests(*args) for args in product(range(1,7),range(1,7),range(5),range(1,25)))
    print(sum(C.values()),'positive a,b cases',dict(sorted(C.items())))
    for d,k in product(range(1,11),range(1,11)):
        fork(d,k)
    print('100 forks, lags 1..7 and radii 0..29')
    for k in (1,11):
        print((2,3,0,k),tests(2,3,0,k))
