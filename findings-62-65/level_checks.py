"""Exact checks of the two walks and of the arithmetic in Levels.md."""
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import comb, factorial, perm

if not __debug__:
    raise RuntimeError("Run without Python optimization.")

def shapes(n, width):
    if n == 0:
        yield ()
    else:
        for i in range(1, min(n, width) + 1):
            for rest in shapes(n-i, i):
                yield (i, *rest)

@cache
def tableaux(shape):
    # The largest label is in a removable corner.
    if not shape:
        return 1
    return sum(tableaux(shape[:i] + ((a-1,) if a>1 else ()) + shape[i+1:])
               for i,a in enumerate(shape)
               if i+1 == len(shape) or a>shape[i+1])

def dimensions(n):
    values = [0]*(n+1)
    for shape in shapes(n, n):
        k = n - shape[0]
        values[k] += tableaux(shape[1:])*tableaux(shape)
    return values

for n in range(1,23):
    D = dimensions(n)
    assert D[0] == 1 and D[n] == 0 and all(v>0 for v in D[1:n])
    for k in range(1, n//2+1):
        assert sum(comb(k,i)*D[i] for i in range(k+1)) == perm(n,k)
        assert D[k] >= (n+1-2*k)*perm(n,k-1)
        for t in range(1,k):
            assert F(D[k],perm(n,t)-1) > 0
print('Young diagram counts agree with tuple identities and dimensions for n=1..22.')

# Exact fixed-point counts from actual permutations, before using
# the binomial formula. U is uniform and H fixes the first point.
for n in range(2,9):
    U,H = [0]*n,[0]*n
    for p in permutations(range(n)):
        fixed = sum(i==v for i,v in enumerate(p))
        for k in range(n):
            count = perm(fixed,k)
            U[k] += count
            if p[0] == 0:
                H[k] += count
    assert all(u == factorial(n) for u in U)
    assert all(h == (k+1)*factorial(n-1) for k,h in enumerate(H))
    for t in range(1,n//2+1):
        # In both examples these are the subgroup weights after
        # symmetrization. The original weights are the square roots.
        for A,w in (([perm(n,k) for k in range(n)],F(1,perm(n,t)-1)),
                    ([F(h,factorial(n-1)) for h in H],F(1,t))):
            before = [1+w*(a-1) for a in A]
            after = [1+w*w*(a-1) for a in A]
            assert before[t] == 2
            levels = []
            for k in range(n//2+1):
                b = before[k] - sum(comb(k,i)*v for i,v in enumerate(levels))
                levels.append(b)
            if A[1]==n:
                assert all(levels[k]==w*dimensions(n)[k] for k in range(1,len(levels)))
            if A[1]==2:
                assert all(after[k]==1+F(k,t*t) for k in range(n))
print('Direct enumeration of every permutation for n=2..8 confirms both mixtures.')

checks = 0
for t in range(1,513):
    r = 41*t//40
    for k in range(1,t//4):
        assert 90*(r-k)*(k+1) <= 41*(t-k)**2
    for j in range(1,t//16+1):
        # Worst retained length for the elementary ratio step.
        ell = t+j
        r = t+j//2
        a = ell-r
        if r>t:
            # At k=t+1 the ratio is largest among k>t.
            assert comb(r,t+1)*64**a <= comb(ell,t+1)*3**a
            checks += 1
print('Low-level ratios for t=1..512 and',checks,'nonempty shortening ranges passed.')

# The series for e lies between its sum through 1/3! and that sum
# plus a geometric majorant of the terms from 1/4! onwards.
e0 = F(8,3)
e1 = e0 + F(1,24)*F(5,4)
assert e1 < F(11,4) and F(11,4)**3 < F(64,3)
t = 10**8
n = 3*t
assert F(11,4)**16 < t and n < e0**20
assert 10**6*20**2 <= t*16
assert t*16//(40*20) == 2_000_000
print('n =',n,'t =',t,'meets the threshold. At least 2000000 extra levels.')
print('b_(t+1) >',n-2*t-1,'for the identity mixture. No large matrix is constructed.')

# u >= 10^6 ln n, a >= 3u/80 - 1, ln n >= 1.
# c = 4/17 for all high levels, c = 3 when k > t.
for c,target in [(F(4,17),2000),(F(3),100000)]:
    slope = F(3,80)*c - F(1,153)
    guaranteed = 1 + 10**6*slope - c
    assert slope > 0 and guaranteed > target
    print('For c =',c,'the guaranteed exponent is at least',guaranteed,'>',target)
