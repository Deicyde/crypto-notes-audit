"""Certify first admissible tuple lengths and degrees by rational logarithm bounds."""
from fractions import Fraction as Q
from functools import lru_cache


def unit_log(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    lower = 2*sum(z**i/i for i in range(1,61,2))
    return lower, lower + 2*z**61/(61*(1-z*z))


@lru_cache(None)
def log_bounds(x):
    x = Q(x)
    e = x.numerator.bit_length()-x.denominator.bit_length()
    e -= (x < 2**e)
    assert e >= 0
    return tuple(a+e*b for a,b in zip(unit_log(x/(2**e)),unit_log(Q(2))))


def passes(c,n,t):
    lo,hi = log_bounds(n)
    a,b = log_bounds(t)
    if t*a >= c*hi*hi:
        return True
    assert t*b < c*lo*lo
    return False


def first(ok):
    lo,hi = 2,4
    assert not ok(lo)
    while not ok(hi):
        lo,hi = hi,2*hi
    while lo+1 < hi:
        mid = (lo+hi)//2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    assert not ok(hi-1) and ok(hi)
    return hi


def rounded(q):
    return -(-q.numerator//q.denominator)


def minimum(c,d):
    # Relax the integer restriction on n only for a necessary condition.
    t0 = first(lambda t: passes(c,d*t,t))
    t = t0
    while not passes(c,rounded(d*t),t):
        t += 1
    n = rounded(d*t)
    assert t <= n and d*t <= n
    print('coefficient',c,'n/t at least',d,'first t',t,'first n',n,'ceiling retries',t-t0)


def after(n,t):
    lo,hi = log_bounds(n)
    a,b = log_bounds(t)
    r = t+t*a//(40*hi)
    assert r == t+t*b//(40*lo)
    return r


for c in [10**6,4096]:
    for d in [Q(1),Q(3)]:
        minimum(c,d)
minimum(4096,Q(17,8))
n = 2**20
assert not passes(10**6,n,n)
print('n',n,'original threshold impossible, reduced first t',first(lambda t: passes(4096,n,t)))
for t in [2**17,3*2**17,8*n//17]:
    assert passes(4096,n,t) and 17*t <= 8*n
    r = after(n,t)
    print('n',n,'t',t,'r',r,'3t <= n',3*t <= n)
    assert Q(r,t*t)+Q(1,n**4) < Q(3,t)
