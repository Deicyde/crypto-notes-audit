"""Exact integer counts. Sizes are numbers of bits, with no probabilistic sampling."""
from itertools import product
from math import prod


def counts(t, m, row):
    B = 1 << t
    d = B**m
    touched = sum(r > 0 for r in row)
    low = d - B**touched * (B-1)**(m-touched)
    high = d - prod(B-(1 << r) for r in row)
    return low, high


def direct(t, m, N):
    # Compare both pointwise extrema against explicit Boolean tables.
    n = t*m*N
    def rule(x):
        return all(any(all(x >> ((i*m+j)*t+v) & 1 for v in range(t))
                       for j in range(m)) for i in range(N))
    table = list(map(rule, range(1 << n)))
    for mask in range(1 << n):
        rows = [[((mask >> ((i*m+j)*t)) & ((1 << t)-1)).bit_count()
                 for j in range(m)] for i in range(N)]
        cols = list(zip(*(counts(t,m,row) for row in rows)))
        assert prod(cols[0]) == sum(table[x & ~mask] for x in range(1 << n))
        assert prod(cols[1]) == sum(table[x | mask] for x in range(1 << n))
    print('direct', (t,m,N), 'masks', 1 << n, 'input/mask pairs', 1 << (2*n))


def profiles(t, m, N):
    # Count all distinct occupancies up to permuting nations, tribes and members.
    B = 1 << t
    d = B**m
    a = d-(B-1)**m
    base = a**N
    options = []
    for h in product(range(m+1),repeat=t):
        k = sum(i*r for i,r in enumerate(h,1))
        if not 0 < k <= m:
            continue
        row = [0]*(m-sum(h)) + [i for i,r in enumerate(h,1) for _ in range(r)]
        options.append((k, *counts(t,m,row)))
    options.sort()
    upper, lower, num = [], [], [0]*(m+1)
    for k in range(m+1):
        loss = ((B-1)**(m-k)*B**k - (B-1)**m)*a**(N-1)
        upper.append((min((a*N*t+k*(B-1)**m)**N // (t*N)**N, d**N)-base+loss,
                      base-loss))
        r = min(k//t,N)
        lower.append(max(loss, d**r*a**(N-r)-base))
    best = [0]*(m+1)
    worst = [base]*(m+1)
    def visit(begin, k, used, low, high):
        num[k] += 1
        scale = a**(N-used)
        value = (high-low)*scale
        assert value <= upper[k][0] and low*scale >= upper[k][1]
        best[k] = max(best[k], value)
        worst[k] = min(worst[k], low*scale)
        if used == N:
            return
        for j in range(begin,len(options)):
            extra, lo, hi = options[j]
            if extra+k > m:
                break
            visit(j,extra+k,used+1,low*lo,high*hi)
    visit(0,0,0,1,1)
    assert all(v >= w for v,w in zip(best,lower))
    assert worst == [entry[1] for entry in upper]
    print('occupancies', (t,m,N), 'profiles',sum(num),'budgets',len(num))


def separate():
    # The paper family. Find the first m with mean at least half.
    t = 8
    N = B = 1 << t
    k = 3*t*B//5
    def ge_half(m):
        return 2*(B**m - (B-1)**m)**N >= (1 << (t*m*N))
    lo, hi = 0, t*B
    while lo+1 < hi:
        mid = (lo+hi)//2
        if ge_half(mid):
            hi = mid
        else:
            lo = mid
    m = hi
    assert ge_half(m) and not ge_half(m-1) and k <= m
    d = B**m
    a = d-(B-1)**m
    r = k//t
    gain = d**r*a**(N-r)-a**N
    assert 4*gain > d**N
    print('printed t=8, m=%d, N=%d, k=%d: maximum > 1/4' % (m,N,k))
    # The formal family, independent of the number and signs of retained nations.
    m = 2*t*B
    v = (B-1)**m
    assert k <= m and 30000*(k*v+t*((B-1)**(m-k)*B**k-v)) < t*B**m
    print('formal t=8, m=%d, k=%d: maximum < 1/30000' % (m,k))


if __name__ == '__main__':
    assert __debug__
    for args in [(2,2,2),(3,2,2)]:
        direct(*args)
    for args in [(2,6,4),(3,18,8),(1,4,11),(2,16,69)]:
        profiles(*args)
    separate()
