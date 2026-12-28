"""Check the original, alternative and optimal packings using integers only."""
from math import isqrt

limit = 512
powers = [1]
while powers[-1] * 3 <= limit:
    powers.append(powers[-1] * 3)
# Independent optimization. Starting with zero parts, append a part of every
# affordable size. A state with sum exceeding the budget is never reached.
best = [0] * (limit + 1)
cases = shortfalls = improves = exact = 0
tight = []
for k in range(1, limit//2+1):
    best = [max((t + best[b-p] for t, p in enumerate(powers) if p <= b and b-p >= k-1),
                default=-1) for b in range(limit + 1)]
    if k < 2:
        continue
    for n in range(2*k, limit+1):
        t = max(i for i, p in enumerate(powers) if k*p <= n)
        x = powers[t]
        old = k*t if t else k//2
        new = k*t if t else (k + (n > 2*k))//2
        opt = k*t + (n-k*x)//(2*x)
        assert old <= new <= opt == best[n]
        assert (k*x if t else k+2*new) <= n
        assert 3*new <= n
        assert n**k <= k**k*9**(old+1)
        assert n**k <= k**k*9**new
        assert n**k <= k**k*8**opt
        if n**k == k**k*8**opt:
            tight.append((n, k))
        if n == 3*k-1 and k%2:
            assert n**k > k**k*9**old
        shortfalls += n**k > k**k*9**old
        improves += new > old
        exact += opt == new
        cases += 1
assert tight == [(6, 3)]
print('admissible (n,k) through', limit, cases)
print('failures if deleting the +1 from the original exponent', shortfalls)
print('alternative strict gains over original', improves, 'optimal capacities reached', exact)
print('equality with base 8 at optimal capacity', tight)
print('n=8 k=3, old capacity 1, new capacity 2, comparison', 8**3, '>', 3**3*9)
checks = 0
for K in [1, 2, 5, 11, 47, 136, 2**128+3]:
    for q in range(1, 301):
        for ell in [K*q*q, K*(q+1)**2 - 1]:
            r = isqrt(ell//K)
            assert r == q and K*r*r <= ell < 4*K*r*r
            checks += 1
print('endpoint tests on torus sizes', checks)
