"""Check the first-step optimum and the simultaneous cap effect with integer tables."""
from fractions import Fraction as F
from itertools import product
from math import comb
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s-1) & mask


def coefficients(values):
    a = values.copy()
    for j in range(len(a).bit_length()-1):
        bit = 1 << j
        for x in range(len(a)):
            if x & bit:
                a[x] -= a[x ^ bit]
    return {i:v for i,v in enumerate(a) if v}


def weight(s):
    return s.bit_count()


def support(coeff, cube):
    return {x for x in cube if sum(a for t,a in coeff.items() if x & t == t)}


def growth(B, free):
    return F(len({x & ~free for x in B}) << weight(free), len(B))


def check(r):
    k, d = 2, 7
    n = 2*k+r+d-k
    cube = range(1 << n)
    X = (1 << k) - 1
    Y = ((1 << k) - 1) << k
    A = ((1 << r) - 1) << k
    Z = ((1 << (k-1)) - 1) << (k+r)
    R = ((1 << (d-k+1)) - 1) << (2*k+r-1)
    assert X + A + Z + R == len(cube)-1
    # The positive product uses only the first min(k,r) of the r freed bits.
    Y &= A
    values = [int(not x&A) + int(x&X == X and not x&Z)*(1+int(x&Y == Y))
              + int(not x&Z and x&R == R) for x in cube]
    assert set(values) == set(range(4)) and values[0] == 1
    poly = coefficients(values)
    assert max(map(weight, poly)) == d
    cert = [int(not x&A) + int(not x&Z) for x in cube]
    assert max(map(weight,coefficients(cert))) <= 3*k
    full = {x for x in cube if cert[x]}
    narrow = {x for x in cube if not x&Z}
    data = {}
    for cap in (False, True):
        future = [len(cube)-1, X|A, X, 0 if cap else X, 0]
        def score(j):
            def durable(t):
                return min(weight(t & future[c])+k*(c-j-1) for c in range(j+1,5))
            terms = {t:weight(t)+durable(t) for t in poly if t&future[j] == t}
            best = max(terms.values())
            good = any(weight(t) < durable(t)+k for t,v in terms.items() if v == best)
            return best, good
        assert score(0) == (3*k-1 + 2*min(k,r), True)
        assert score(2) == ((k, False) if cap else (2*k, True))
        factors = []
        for b in (1,2,3):
            free = future[b] ^ future[b+1]
            deriv = {}
            for w in subsets(future[b+1]):
                dc = {t^w:a for t,a in poly.items() if t&w == w}
                top = min(weight(w & future[c]) + k*(c-1) for c in range(b+1,5))
                deriv[w] = top, max(map(weight,dc),default=-1), support(dc,cube)
            peak = max(t for t,_,S in deriv.values() if S)
            paper, lean = [F(1)], [F(1)]
            for guess in range(peak-2*k*b+1, peak+1):
                rows = [(deg,S) for t,deg,S in deriv.values() if t >= guess]
                union = set().union(*(S for _,S in rows))
                g = growth(union,free)
                if max(deg for deg,_ in rows) <= 3*k*b:
                    paper.append(g)
                else:
                    assert b == 1 and union == full
                if b == 1:
                    assert union == (full if guess <= k else narrow)
                lean.append(g)
            factors.append((max(paper),max(lean)))
        target = 1/(F(1,2**(k-1)) + (1-F(1,2**(k-1)))/2**r)
        assert factors[0] == (1,target)
        assert all(u == v for u,v in factors[1:])
        data[cap] = (factors[0], factors[1][0]*factors[2][0])
    assert data[True] == data[False]
    print(f"k={k} r={r} cube={len(cube)} first ratio={target} later product={data[True][1]} final flag=True -> False")


def signed(d):
    # Integer moments for the signed functional on a nonempty block.
    moment = [0]*(1 << d)
    for w in range(1,1 << d):
        coefficient = (-1)**(weight(w)-1)
        for t in subsets(w):
            moment[t] += coefficient
    assert moment == [1]+[0]*(2**d-2)+[(-1)**(d-1)]
    # Check all possible sizes of intersections of a monomial with the three blocks.
    checked = 0
    for sizes in product(range(d+1),repeat=3):
        if sum(sizes) > d:
            continue
        for live in product((0,1),repeat=3):
            v = 1
            for i,j in zip(sizes,live):
                v *= moment[2**i-1] if j else int(i == 0)
            expect = int(sum(sizes) == 0) + (-1)**(d-1)*sum(j for i,j in zip(sizes,live) if i == d)
            assert v == expect
            checked += 1
    print(f"d={d}: {checked} signed block size and activation tests")
    assert checked == 8*comb(d+3,3)


for r in range(1,7):
    check(r)
for d in (3,7,10,14):
    signed(d)
