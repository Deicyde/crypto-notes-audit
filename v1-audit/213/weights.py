"""Integer checks of the cyclic branch in Weights.md. Python 3.10+."""
from itertools import product
from math import gcd

def outside(p, j):
    return 2*p**j - 3 if j else 0

def profile(p, a, change=False):
    row = [outside(p, i+1)-outside(p, i) for i in range(a)]
    if change:
        row[0] += 2
        row[1] -= 2
    return tuple(row)

def feasible(p, xs):
    return all(sum(xs[:j]) >= outside(p, j) for j in range(1,len(xs)+1))

def capacity(p, xs):
    # A separate 0/1 knapsack calculation. A missing total is encoded as -1.
    q = p**len(xs)
    best = [0]+[-1]*(q-1)
    for i,c in enumerate(xs):
        d = p**i
        for _ in range(c):
            for j in range(q-1,d-1,-1):
                if best[j-d] >= 0:
                    best[j] = max(best[j], best[j-d]+1)
    assert best[-1] >= 0
    return max(best)

def profiles(p, a):
    def generate(k, total):
        if k == 1:
            yield (total,)
        else:
            for j in range(outside(p,k-1),total+1):
                for low in generate(k-1,j):
                    yield low+(total-j,)
    return generate(a,outside(p,a))

def exact(p, a):
    q,h = p**a,a//2
    cost = 2*(p**(2*h)-1)//(p+1)-1
    return outside(p,h)+(q-1-cost)//p**h

def weight(p,xs):
    return sum(p**i*c for i,c in enumerate(xs))

def signed(p, q, shifts):
    # Direct expansion in the basis X^g, independent of the weights formula.
    row = [1]+[0]*(q-1)
    for v in shifts:
        row = [(row[(i-v)%q]-row[i])%p for i in range(q)]
    return row

def sublists(xs):
    return product(*(range(c+1) for c in xs))

def shifts(p, xs):
    return [p**i for i,c in enumerate(xs) for _ in range(c)]

def sub(xs,ys):
    return tuple(x-y for x,y in zip(xs,ys))

def generated(p,q,xs):
    return gcd(q,*shifts(p,xs))

def rests(p, a):
    # Enumerate assignments up to permutations of identical occurrences.
    # The changed profile forces every gap to have nothing above it.
    q = p**a
    pool = profile(p,a,True)
    assert feasible(p,pool)
    for j in range(1,a+1):
        outsiders = pool[:j]
        assert weight(p, outsiders) > 2*(p**j-1)
        if q <= 16:
            for xs in sublists(outsiders):
                left,right = (signed(p,p**j,shifts(p,u))
                              for u in (xs,sub(outsiders,xs)))
                assert not (any(left) and any(right))
    totals = []
    def search(rem, M, N, picked, score, depth):
        if not any(rem):
            # The next level is empty. Nothing may climb to it.
            if M == N == 1:
                ans = signed(p,q,picked)
                assert len(set(ans)) == 1 and ans[0] != 0
                totals.append((score, depth, len(picked)))
            return
        for level in sublists(rem):
            if not any(level):
                continue
            w = weight(p,level)
            if not M-N <= w < M:
                continue
            # Independently check the product and all failed insertions.
            terms = shifts(p,level)
            assert any(signed(p,M,terms))
            for v in shifts(p,sub(pool,rem)):
                assert not any(signed(p,M,terms+[v]))
            witness = next(z for z in sublists(level) if weight(p,z) == M-N)
            search(sub(rem,level), N, generated(p,N,level), picked+shifts(p,witness),
                   score+(depth+1)*sum(level), depth+1)
    for rem in sublists(pool):
        if weight(p,rem) <= 2*(q-1):
            level0 = sub(pool,rem)
            assert any(level0)
            search(rem, q, generated(p,q,level0), [], 0, 0)
    assert totals
    best = max(t[0] for t in totals)
    print(f"q={q} changed pool: {len(totals)} resting assignments, "
          f"{sum(t[0]==best for t in totals)} maximize score {best}, "
          f"witness sizes {sorted({t[2] for t in totals})}")

for p,a in [(2,2),(2,3),(2,4),(3,2),(3,3),(5,2)]:
    q = p**a
    xs = profile(p,a)
    assert feasible(p,xs)
    checks = [capacity(p,z) for z in profiles(p,a)]
    assert min(checks) == capacity(p,xs) == exact(p,a)
    print(f"q={q}: {len(checks)} profiles, shortest maximum length "
          f"{min(checks)} vs {q-1}")
    rests(p,a)

for p,a in [(2,2),(2,3),(3,2)]:
    q = p**a
    tests = 0
    for xs in sublists(profile(p,a)):
        for units in (1,-1,p+1):
            vs = [units*v for v in shifts(p,xs)]
            row = signed(p,q,vs)
            assert any(row) == (weight(p,xs)<q)
            if weight(p,xs)==q-1:
                assert len(set(row))==1 and row[0]
            tests += 1
    print(f"q={q}: {tests} direct signed products")

for p in [2,3,5,7,11]:
    for a in range(2,65):
        q = p**a
        xs = profile(p,a)
        left = q-1
        used = 0
        for j,c in enumerate(xs):
            k = min(c,left//p**j)
            used += k
            left -= k*p**j
        assert used == exact(p,a)
        assert weight(p,profile(p,a,True))>2*(q-1)
print("315 larger arithmetic checks through exponent 64")
