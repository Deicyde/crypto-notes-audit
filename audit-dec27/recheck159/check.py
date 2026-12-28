"""Exact counts for the square program and independent layered recurrence."""
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb, gcd
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable Python assertions")
if len(sys.argv) == 2:
    path = Path(sys.argv[1]) / "notes/000159-rank-method-barrier/lean/RankBarrier/Definitions.lean"
    assert sha256(path.read_bytes()).hexdigest() == "13907c6ea59c3e58f38f397a25c5fc9b21b73354a8f64182229da3165c48f0c8"
else:
    assert len(sys.argv) == 1


def evaluated(seed, n, d, w):
    """Original square product, with all n variables specialized to 1."""
    row = [1]+[0]*(w-1)
    for layer in range(d):
        start = n*w*w*layer
        M = [sum(seed[i:i+n]) for i in range(start, start+n*w*w, n)]
        row = [sum(z*M[i*w+j] for i, z in enumerate(row)) for j in range(w)]
    return row[0]


@lru_cache(maxsize=None)
def reachable(B, n, widths, p=1, r=1):
    """Transition by the number reached. Includes unused outgoing slots."""
    if not widths:
        return B**(n*(p-r)) * (B**(n*r)-1)
    w = widths[0]
    x = B**(n*r)-1
    return B**(n*(p-r)*w) * sum(
        comb(w,i) * x**i * reachable(B,n,widths[1:],w,i)
        for i in range(w+1)
    )


for n,d,w,B in [(1,2,1,2), (1,2,2,3), (2,2,2,2), (1,3,2,2), (2,3,1,4),
                (1,4,2,2), (1,1,3,2), (2,1,2,3), (2,3,2,1)]:
    full = n*d*w*w
    K = n*(2*w + (d-2)*w*w) if d >= 2 else n
    best = (n*(B-1))**d * w**(d-1)
    hits = top = 0
    for seed in product(range(B),repeat=full):
        value = evaluated(seed, n,d,w)
        assert 0 <= value <= best
        hits += value != 0
        top += value == best
    assert top == B**(full-K)
    N = reachable(B,n,(w,)*(d-1))
    assert hits == N*B**(full-K)
    assert Fraction(hits, B**full).denominator == B**K
    print(f"n={n} d={d} w={w} B={B} | square {hits}/{B**full} | effective {N}/{B**K}")

cases=0
for length in range(4):
    for widths in product((1,2,3),repeat=length):
        for n,B in product((1,2,3),(2,3,4,5,6,7,8,10,12)):
            r = reachable(B,n,widths)
            assert gcd(B, r) == 1
            assert (r - (-1)**(sum(widths)+1)) % B == 0
            cases += 1
print(f"Additional reachable-set counts | {cases} congruences including composite grids")

n,d,a,B = 1,2,1,8
gap = Fraction(1,2)
kappa = 4*(a/gap)**2
w = int(96*kappa*n*d**6)
K = 2*w
assert w == 98304
q = Fraction(1) - Fraction(2*B-1,B*B)**w
assert q.denominator == B**K == 2**589824
assert q > Fraction(7,8) > (1-gap)*(1-Fraction(a*d,B)) == Fraction(3,8)
assert (1-gap)*(1-Fraction(a*(d+1),B)) == Fraction(5,16)
print(f"Theorem width | {w} | square slots {n*d*w*w} | effective {K} | denominator 2^589824")
