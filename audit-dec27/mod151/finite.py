"""Enumerate weight pairs and the numerical bound in the threshold recurrence."""
from math import comb
from functools import lru_cache
from itertools import product

cases = used = first = widths = sharp = 0
for n in range(5,257):
    best = {}
    for q in range(3,n+3):
        jumps = [k for k in range(1,n)
                 if ((k-1) % q == 0) != ((k+1) % q == 0)]
        radius = max((min(k,n-k) for k in jumps), default=0)
        best[q] = radius
        middle = any(n <= 4*k <= 3*n for k in jumps)
        assert middle == (4*(q-1) <= 3*n)
        cases += 1
        used += middle
        first += middle and n < 4*q
    for r in range(2,(n-1)//2+1):
        covered = all(best[q] >= r for q in range(3,n-r+2))
        assert covered == (3*r <= n+5)
        widths += 1
        if covered:
            assert all((h >= r) == (q+(r-1) <= n) for q,h in best.items())
            sharp += 1
print(f'Middle test: {cases} (n,q) pairs, {used} pass, {first} pass below the proof cutoff')
print(f'Radius test: {widths} (n,r) pairs, {sharp} have all the required jumps')
print('At n = 12: (q, possible middle jumps)')
for q in [3,8,10,11,12]:
    print(q, [k for k in range(3,10) if ((k-1)%q == 0) != ((k+1)%q == 0)])
# No pruning of impossible subproblems. This only overcounts literal leaves.
cost = [0,1] + [0]*20
for d in range(1,81):
    cost = [2*sum(cost[:k+1]) for k in range(22)]
    for k in range(1,22):
        assert cost[k] == 2**d * comb(d+k-2,k-1)
        assert 3**d * cost[k] <= 8**d * 4**(k-1)
    if d % 4 == 0:
        t=d//4
        assert cost[t+1] <= 203**t
        if t in [1,2,4,8,16]:
            n=16**t
            print(f't={t}: n={n}, s=t, tree budget={n+cost[t]+cost[t+1]}, n^2={n*n}')
# Check the construction directly on complete and
# unequal splits up to 17 points.
@lru_cache(maxsize=32768)
def masks(x, depth):
    if depth==0:
        assert len(x)<=1
        return [True, bool(x) and not x[0], False, False]
    m=min(len(x),2**(depth-1))
    a,b=masks(x[:m],depth-1),masks(x[m:],depth-1)
    return [any(a[i] and b[k-i] for i in range(k+1)) for k in range(4)]
total=0
for n in range(1,18):
    for x in product((0,1),repeat=n):
        z=masks(x,(n-1).bit_length())
        assert z==[k <= n-sum(x) for k in range(4)]
        for s in range(3):
            if 2*s<n:
                ans=not any(x) or (z[s] and not z[s+1])
                assert ans == (sum(x) % (n-s) == 0)
                total+=1
print(f'Leaf model: checked {total} (assignment, deficit) pairs through 17 inputs')
