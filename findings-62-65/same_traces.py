"""Two laws with identical one-step fixed points and all twisted traces."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations
from math import factorial

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')

def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))

def compose(g, h):
    return tuple(g[i] for i in h)

def fixed(g):
    return tuple(i for i, v in enumerate(g) if i == v)

def cycle_type(g):
    sizes, seen = [], set()
    for a in range(len(g)):
        if a in seen:
            continue
        i, d = a, 0
        while i not in seen:
            seen.add(i)
            i, d = g[i], d+1
        sizes.append(d)
    return tuple(sorted(sizes))

def representative(shape):
    # In consecutive pairs (0,1), (2,3), ... place the first 2*floor(r/2)
    # slots of each r-cycle. Use the remaining labels for singleton slots.
    pairs = sum(r//2 for r in shape)
    assert pairs >= sum(shape)//3 and min(shape) >= 2
    regular, leftover = 0, 2*pairs
    g = [-1]*sum(shape)
    for r in shape:
        cyc = list(range(regular, regular + 2*(r//2)))
        regular += len(cyc)
        if r%2:
            cyc.append(leftover)
            leftover += 1
        for i, j in zip(cyc, cyc[1:] + cyc[:1]):
            g[i] = j
    assert cycle_type(g) == shape
    assert all(g[2*i] == 2*i+1 for i in range(pairs))
    return tuple(g)

def histogram(law, statistic):
    out = Counter()
    for g, count in law.items():
        out[statistic(g)] += count
    return out

def canonical(g):
    free = [i for i in range(len(g)) if g[i] != i]
    if not free:
        return g
    pattern = representative(tuple(r for r in cycle_type(g) if r > 1))
    h = list(range(len(g)))
    for i,j in enumerate(pattern):
        h[free[i]] = free[j]
    return tuple(h)

def laws(n, s):
    identity = tuple(range(n))
    A, B = Counter(), Counter()
    for g in permutations(identity):
        if g != identity and len(fixed(g)) >= s:
            continue
        A[g] = 2*n
        h = canonical(g)
        B[g] += 2
        B[h] += n-1
        B[inverse(h)] += n-1
    assert set(A) == set(B) and sum(A.values()) == sum(B.values()) == 2*n*len(A)
    assert all(B[inverse(g)] == B[g] for g in A)
    assert histogram(A, lambda g: (fixed(g),cycle_type(g))) == histogram(B, lambda g: (fixed(g),cycle_type(g)))
    assert histogram(A, cycle_type) == histogram(B, cycle_type)
    assert 2*len(A) > factorial(n)
    assert 3*sum(not fixed(g) for g in A) >= factorial(n)
    for i in range(n//3):
        assert 12*sum(w for g,w in B.items() if g[2*i] == 2*i+1) >= sum(B.values())
    return A,B

def square(P):
    R = defaultdict(int)
    for g,w in P.items():
        for h,v in P.items():
            R[compose(g,h)] += w*v
    assert sum(R.values()) == sum(P.values())**2
    return R

def score(P):
    n = len(next(iter(P)))
    # On all n coordinates the action is regular.
    return F(factorial(n)*sum(w*w for w in P.values()), sum(P.values())**2)

def count(P, k):
    # Directly compute the k-tuple transition probabilities, using integer weights.
    total = 0
    n = len(next(iter(P)))
    for x in permutations(range(n), k):
        dest = histogram(P, lambda g: tuple(g[i] for i in x))
        total += sum(w*w for w in dest.values())
    return F(total, sum(P.values())**2)

def twisted(P, k):
    # All shuffles of the first floor(k/2) positions. This is a direct count.
    n = len(next(iter(P)))
    answers = []
    for pi in permutations(range(k//2)):
        idx = pi + tuple(range(k//2,k))
        total = 0
        for x in permutations(range(n), k):
            y = tuple(x[i] for i in idx)
            total += sum(w for g,w in P.items() if all(g[i] == j for i,j in zip(x,y)))
        answers.append(F(total, sum(P.values())))
    return answers

def mean_sq(values):
    return sum(x*x for x in values)/len(values)

for n in range(4,9):
    s = max(2,n//3)
    A,B = laws(n,s)
    assert (factorial(n)-len(A))*factorial(s)<factorial(n)
    print(f'n={n}, support={len(A)}, same fixed sets and cycle types in distribution')
    if n == 6:
        AA,BB = square(A),square(B)
        assert len(AA) == len(BB) == factorial(n)
        print(f'  full tuple scores before doubling: A={score(A)}, B={score(B)}')
        print(f'  full tuple scores after doubling: A={score(AA)}, B={score(BB)}')
        k = 4
        assert twisted(A,k) == twisted(B,k)
        print(f'  4-tuple raw twisted traces: {", ".join(map(str,twisted(A,k)))}')
        for label,P,PP in [('A',A,AA),('B',B,BB)]:
            x,y = count(P,k),count(PP,k)
            raw,comp = mean_sq(twisted(P,k)), mean_sq(twisted(PP,k))
            assert raw < 1 <= x and y <= comp
            assert twisted(PP,k)[0] == x
            if label == 'A':
                assert x <= 2 and y <= 2
            print(f'  {label}, raw test: {x} > {raw}, comparison test: {y} <= {comp}')

n,t = 2**28, 2**26
assert 3*t <= n and 10**6 * 28**2 < 26*t  # log(2) < 1
j, nxt = (26*t)//(16*28), t+(26*t)//(40*28)
ell = t+j
assert t < nxt <= ell <= n-2 and ell//2 >= 3 and nxt <= n//3
s = t//2
assert 2 <= s <= ell//2 and s*(s-1) > n
assert F(1,n) < F(3,t)
assert n >= 128 and (n//2) >= 64
assert F(4,8) == F(1,2)  # n! >= (n/2)^(n/2) >= 8^n
assert n.bit_length() < n  # n < 2^n

assert F(n//3,12**4) > 4300
print(f'n={n}, t={t}, j={j}, long={ell}, shuffle={ell//2}, target={nxt}')
print(f'  uniform variation bounds: A < 1/{s}!, B >= 1-2/{n}')
print(f'  A after doubling <= 1+{F(1,n)} < 1+{F(3,t)}')
print(f'  B after doubling >= {F(n//3,12**4)} > 4300')
