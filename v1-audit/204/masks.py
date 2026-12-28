"""Reproduce the threshold arithmetic and finite parity checks. Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def bias(d):
    return (1-Q(2, d))**((d+2)//3)


def good(d):
    return d <= (24, 76, 50)[d % 3]


for d in range(3, 800):
    if good(d):
        assert bias(d) < Q(4999, 10000)
    else:
        assert bias(d) > Q(5002, 10000)
    assert bias(d) < bias(d+3)
for r in range(3):
    last = max(d for d in range(3, 80) if d % 3 == r and good(d))
    print("Class", r, "last one", last, "next requires two", last+3,
          "bias per million", int(10**6*bias(last)), int(10**6*bias(last+3)))
# Check the numerical losses uniformly over the range in the constructive case.
for d in range(1, 77):
    if not good(d):
        continue
    h = (d+2)//3
    u = Q(1, 10**16*d**3)
    target = Q(1, max(d, 3))
    q = target-Q(1, 10**7)
    assert h <= 26 and 0 < q < Q(1, 3)
    assert q + 2*u + Q(1, 2*10**7) < Q(1, d)
    real_u = Q(1, 2**(400*d))
    lower = (1-(1-2*q)**h)/2 - h*Q(1, 10**9) - real_u*(2*10**7)**2
    assert lower > Q(1, 4) + Q(1, 25000)
assert Q(4, 9)*Q(99, 100)*(1-Q(1, 10**9)) >= Q(43, 100)
assert 1+Q(43, 100)+Q(43, 100)**2/2 > Q(3, 2)
print("One-bit constructive margin > 1/25000 on all", sum(good(d) for d in range(1, 77)), "parameters")


def odd(N, w, h):
    return Q(sum(comb(w, j)*comb(N-w, h-j) for j in range(1, h+1, 2)), comb(N, h))


# Direct sampling without replacement at the full allowed parity weight.
for d in (27, 79, 53):
    N = 2**(400*d)
    h = (d+2)//3
    observed = odd(N, N//d, h)
    assert abs(observed-(1-bias(d))/2) <= Q(comb(h, 2)+h, N)
    assert observed < Q(1, 4)
    print("Distance parameter", d, "errors", h, "length exponent", 400*d,
          "odd samples per billion, floor", int(observed*10**9))
cases = 0
for N in range(2, 101):
    for d in range(3, min(N, 35)+1):
        h = (d+2)//3
        for w in range(N//d+1):
            prob = odd(N, w, h)
            assert prob <= (1-bias(d))/2 + Q(comb(h, 2), N)
            cases += 1
print("Finite samples without replacement", cases)


def bucket_list(n, generators):
    B = 2**len(generators[0])
    buckets = []
    for rows in generators:
        fibres = [0]*B
        for z in range(2**n):
            j = sum(((z & r).bit_count() % 2) << i for i, r in enumerate(rows))
            fibres[j] |= 1 << z
        assert all(c.bit_count()*B == 2**n for c in fibres)
        buckets.extend(fibres)
    return B, buckets


# Count the actual XOR values, using overlapping buckets and a repeated hash.
n = 3
N = 2**n
B, buckets = bucket_list(n, [(1, 2), (3, 4), (3, 4), (5, 7)])
u = Q(1, B)
law = Counter({0: 1})
for m in range(1, 10):
    nxt = Counter()
    for a, v in law.items():
        for b in buckets:
            nxt[a ^ b] += v
    law = nxt
    q = (1-(1-2*u)**m)/2
    assert sum(k.bit_count()*v for k, v in law.items()) == N*q*law.total()
    var = sum(v*(Q(k.bit_count(), N)-q)**2 for k, v in law.items()) / law.total()
    assert var <= m*u*u
    for i in range(N):
        for j in range(N):
            joint = Q(sum(v for k, v in law.items() if (k >> i) & (k >> j) & 1), law.total())
            r = Q(sum(1 for k in buckets if (k >> i) & (k >> j) & 1), len(buckets))/u
            assert joint-q*q == ((1-4*u*(1-r))**m-(1-2*u)**(2*m))/4
    for word in range(2**N):
        p = Q(sum((k & word).bit_count() % 2 for k in buckets), len(buckets))
        pr = Q(sum(v for k, v in law.items() if (k & word).bit_count() % 2), law.total())
        assert pr == (1-(1-2*p)**m)/2
print("XOR law checks", (2**N)*9, "pair covariances", N*N*9)

# Independently count both output bits and their union size on four positions.
B, buckets = bucket_list(2, [(1,), (2,), (3,)])
law = Counter({(0, 0): 1})
for m in range(1, 13):
    nxt = Counter()
    for (a, b), v in law.items():
        for k in buckets:
            for pair in ((a ^ k, b), (a, b ^ k), (a ^ k, b ^ k)):
                nxt[pair] += v
    law = nxt
    assert all((a | b).bit_count() <= m*4//B for a, b in law)
    for word in range(16):
        p = Q(sum((k & word).bit_count() % 2 for k in buckets), len(buckets))
        reject = sum(v for (a, b), v in law.items()
                     if (a & word).bit_count() % 2 or (b & word).bit_count() % 2)
        assert Q(reject, law.total()) == Q(3, 4)*(1-(1-4*p/3)**m)
print("Two-bit law checks", 16*12)
