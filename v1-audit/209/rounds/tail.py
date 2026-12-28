"""Exact check of Note 209's moving window. Python 3.10+."""
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random


def subs(s):
    x = s
    while True:
        yield x
        if not x:
            return
        x = (x - 1) & s


def survivors(life, c):
    return sum(1 << i for i, t in enumerate(life) if t >= c)


def rating(W, alive, b, k):
    return min((W & alive[c]).bit_count() + k*(c-1) for c in range(b+1, len(alive)))


def good(P, life, k):
    live = [survivors(life, c) for c in range(max(life)+2)]
    scores = [(s.bit_count()+rating(s, live, 0, k), rating(s, live, 0, k) > s.bit_count()-k)
              for s in P if not s & ~live[0]]
    return max(scores)[1]


def growth(P, life, k):
    # Raw integer guesses in the paper. The degree restriction is automatic.
    assert P[0] and max(w.bit_count() for w in P) < 3*k
    live = [survivors(life, c) for c in range(max(life)+2)]
    bits = range(1 << len(life))
    answers = []
    for b in range(1, len(live)-1):
        R = live[b] ^ live[b+1]
        if not R:
            continue
        supp = {}
        for W in subs(live[b+1]):
            terms = [(S ^ W, a) for S, a in P.items() if not W & ~S]
            if terms:
                supp[W] = {x for x in bits if sum(a for S, a in terms if not S & ~x)}
        rates = {W: rating(W, live, b, k) for W in supp}
        top = max(rates.values())
        best = F(1)
        for D in range(top - 2*k*b + 1, top+1):
            U = set().union(*(B for W, B in supp.items() if rates[W] >= D))
            expanded = len({x & ~R for x in U}) << R.bit_count()
            best = max(best, F(expanded, len(U)))
        answers.append(best)
    return prod(answers, start=F(1))


def compare(P, life, h, k):
    capped = [min(x, h) for x in life]
    ratio = growth(P, capped, k) / growth(P, life, k)
    z = max(0, max(w.bit_count() for w in P)-2*k)
    s = F(1, 2**z)
    assert ratio <= 1/(s+(1-s)/2**min(life.count(1),max(w.bit_count() for w in P)))
    return ratio


for k, z, r in [(2, 1, 1), (2, 1, 5), (2, 1, 6), (3, 1, 2), (3, 2, 2), (4, 3, 1)]:
    life = [1]*r + [0]*z + [3]*(2*k)
    a = min(r, 2*k+z)
    P = {S: (-1)**S.bit_count() for S in subs((1 << a)-1)}
    P[((1 << (z+2*k))-1) << r] = 1
    ratio = compare(P, life, 2, k)
    s = F(1, 2**z)
    assert ratio == 1/(s+(1-s)/2**a)
    for shift in range(-2, 58):
        flags = [good(P, [x+shift for x in sample], k)
                 for sample in [life, [min(2, x) for x in life]]]
        assert flags[0] == flags[1]
        if shift == 0 or r < k:
            assert all(flags)
    print(f'k={k} d={2*k+z} r={r} cap/original={ratio}')

for d in range(2, 6):
    P = {0: 1, (1 << d)-1: -1}
    for life in product(range(4), repeat=d):
        for h in (1, 2):
            gap = sum(h <= t < max(life) for t in life)
            assert compare(P, life, h, d+1) == F(1, 2**gap)
    print(f'd={d} reverse cases={2*4**d} max original/cap={2**(d-1)}')

rng = Random(209)
for _ in range(500):
    P = {0: 1}
    P.update({w: rng.choice((-1, 1)) for w in range(1, 32) if rng.randrange(3) == 0})
    life = [rng.randrange(6) for _ in range(5)]
    compare(P, life, rng.randrange(1, 5), 2)
print('Additional signed polynomial cases=500')
theta = F(1, 2**24)
for h in (1, 2):
    prefix = 2*sum((1-theta)*theta**(2*s+1) for s in range(h, h+10))
    exact = 2*theta**(2*h+1)/(1+theta)
    assert prefix == exact*(1-theta**20)
    print(f'd=2 h={h} mean uncapped minus capped log loss / ln 2 = {exact}')
