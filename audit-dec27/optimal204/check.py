"""Exact checks. No assumption that the numerical bucket counts are admissible hashes."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions")


def avoid(n,q,h):
    return F(comb(n-q,h),comb(n,h))


def ceil(a,b):
    return (a+b-1)//b


pairs = cases = 0
for n in range(1,11):
    for q in range(n+1):
        queries = [set(S) for S in combinations(range(n),q)]
        for h in range(n+1):
            words = [set(S) for S in combinations(range(n),h)]
            hits = sum(not u.isdisjoint(v) for u in queries for v in words)
            pairs += len(queries)*len(words)
            cases += 1
            assert F(hits,len(queries)*len(words)) == 1-avoid(n,q,h)
            assert avoid(n,q,h) == avoid(n,h,q) <= (1-F(q,n))**h
print('Complete subset enumeration | size triples',cases,'pairs',pairs)
assert pairs == sum(4**n for n in range(1,11))

# All ordered independent draws, including repetitions, on small bucket sets.
samples = cases = 0
for b in range(1,9):
    for m in range(5):
        draws = list(product(range(b),repeat=m))
        for w in range(b+1):
            cases += 1
            samples += len(draws)
            missed = sum(all(y >= w for y in draw) for draw in draws)
            lack = F(missed,len(draws))
            assert lack == (1-F(w,b))**m
            if 1000*m*w >= 297*b:
                assert lack <= F(3,4)
            if m*w >= b:
                assert lack <= F(1,2)
print('Independent draws | parameter triples',cases,'samples',samples)

check = 0
for d in range(2,129):
    h = ceil(d,3)
    q = F(1,d)
    limit = 1-(1-q)**h
    for n in (2*d,17*d+1,613*d+17):
        actual = 1-avoid(n,n//d,h)
        assert actual <= limit+F(h*h,n-h)
    for s in (100,128*d*d):
        D = 4*s*d
        for b in (100*D,1 << (100*D).bit_length(), 123*D+1):
            k = (s-1)*b//(s*d)
            m = b//(s*d)
            assert (k+m)*d <= b and b >= k+h
            near = (1-F(1,s))*(1-avoid(b,k,h))
            assert near >= limit-F(2,s)
            assert m*(1-F(1,s))*D >= b
            assert F(1,4) < limit-F(2,s) <= F(1,2)
            check += 1
            if b >= 16*h*d*d:
                t = ceil(b,2*d*h)
                x = F(h,b)
                assert b//d <= 2*h*t and q <= 2*t*x and 16*t*x <= 8*q + q*q
                assert (1-t*x)**(2*h) >= (1-q)**h + F(h,16*d*d)
                if s == 128*d*d:
                    assert near > limit-F(h,16*d*d)
    if d in (2,3,27,53,79,128):
        print('d =',d,'h =',h,'limiting supremum %.9f'%float(limit),
              'independent ceiling %.9f'%float(limit-F(h,16*d*d)))
print('Exact correlated test parameters | cases',check)
