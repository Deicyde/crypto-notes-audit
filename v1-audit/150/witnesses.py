"""Exact integer verification of the layouts. No asymptotic cutoff is inferred."""
from math import ceil, log2

def least(test):
    lo, hi = 0, 1
    while not test(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if test(mid):
            hi = mid
        else:
            lo = mid
    assert test(hi) and not test(hi-1)
    return hi

def root(x, d):
    return least(lambda y: y**d >= x)

def parameters(s, d):
    r, k = 500*(s+4), s+3
    target = 1 << (50*k)
    # Floating point only proposes a candidate. Verify both sides exactly.
    ell = ceil(50*k/log2(r))
    value = r**ell
    assert value//r < target <= value
    return r, k, ell, r*(1+20*ell*(10*k)**(d-3))

def monomials(m, n, r):
    # A block with group lengths g_i contributes sum_{i<j} g_i*g_j.
    h = root(r**9, 10)
    assert m + r*h <= n and r <= m
    answer, g = 0, m//r
    for i in range(0, r, h):
        j = min(i+h, r)
        total = j*m//r - i*m//r
        big = total - (j-i)*g
        assert 0 <= big <= j-i
        squares = big*(g+1)**2 + (j-i-big)*g**2
        answer += (total**2 - squares)//2
    return answer

def edges(r):
    h = root(r**9, 10)
    full, tail = divmod(r, h)
    return (full*h*(h-1) + tail*(tail-1))//2

def disjoint_tests(large, small):
    # Charge every removed edge to one of at most four group indices.
    assert large > small
    left = edges(large) - edges(small) - (small+1)
    cost = 4*(root(large**9, 10)-1)
    assert left > 0
    tests = (left+cost-1)//cost
    assert cost*(tests-1) < left <= cost*tests
    return tests

def check(a, d):
    m = 1 << a
    n = least(lambda z: z >= m and (z-m)**100 >= z**99)
    assert n-root(n**99, 100) == m
    assert parameters(1,d)[-1] <= m
    s = least(lambda t: parameters(t,d)[-1] > m) - 1
    r, k, ell, cost = parameters(s, d)
    assert cost <= m < parameters(s+1,d)[-1]
    assert 2**s >= 4*m and r == 500*(k+1)
    q = root(m*a,d-1)
    x, y = (monomials(m,n,u) for u in [r,q])
    assert x != y
    print(d, m, n, s, ell, r, q, x, y, disjoint_tests(max(r,q), min(r,q)))

print("D m n s ell r_paper r_Lean terms_paper terms_Lean disjoint_tests")
for depth in (4, 5):
    for exponent in (48, 54, 60):
        check(exponent, depth)
