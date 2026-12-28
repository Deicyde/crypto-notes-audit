"""Exact finite checks of the sample test, and the cost of full enumeration."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")


def strings(l):
    # Store length as well as value. Short strings are padded on the right.
    return [(i, j << (l-i)) for i in range(l+1) for j in range(1 << i)]


def accepts(prefix, w, r, l):
    size, word = w
    if prefix == "10":
        return bool(r >> (l-2))
    if prefix == "00":
        return not (r >> (l-2))
    if prefix == "01" or size != l:
        return False
    mask = word ^ ((1 << l)-1)
    return mask == 0 or bool((r & mask).bit_count() % 2)


def flags(prefix, hist, l):
    m = sum(hist)
    bad = convinced = False
    for w in strings(l):
        counts = [sum(c * accepts(prefix, w, r ^ u, l) for r, c in enumerate(hist))
                  for _, u in strings(l)]
        bad |= any(6*abs(t-counts[0]) >= m for t in counts)
        convinced |= 2*counts[0] > m
    return bad, convinced


m = 72*(2*2+4)
for prefix in ("10", "00", "11", "01"):
    probs = [Q(sum(accepts(prefix, w, r, 2) for r in range(4)), 4)
             for w in strings(2)]
    assert (max(probs) >= Q(2, 3) if prefix[0] == "1" else max(probs) <= Q(1, 3))
    flags_seen = [flags(prefix, h, 2) for h in
                  ([m, 0, 0, 0], [0, m, 0, 0], [m//4]*4)]
    if prefix in ("10", "00"):
        assert set(flags_seen[:2]) == {(True, False), (True, True)}
    assert flags_seen[-1] == (False, prefix[0] == "1")
    print(prefix, "m =", m, "flags on 00, 01, uniform", flags_seen)


def histograms(m):
    for a in range(m+1):
        for b in range(m-a+1):
            for c in range(m-a-b+1):
                yield a, b, c, m-a-b-c


for m in (6, 12, 24, 48):
    tested = steady = 0
    for f in product(range(2), repeat=4):
        maps = [[r ^ u for r in range(4) if f[r]] for u in range(4)]
        for h in histograms(m):
            counts = [sum(h[r] for r in cols) for cols in maps]
            j = counts[0]
            tested += 1
            if max(abs(t-j) for t in counts)*6 < m:
                steady += 1
                assert 6*abs(m*sum(f)-4*j) < 4*m
                assert (3*sum(f) < 8 or 2*j > m) and (3*sum(f) > 4 or 2*j < m)
            if f in ((0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0)):
                assert (max(abs(t-j) for t in counts)*6 >= m) == (12*j <= 5*m or 12*j >= 7*m)
    assert tested == 16*comb(m+3, 3)
    print("m =", m, "truth table/histogram pairs", tested, "steady", steady)

pairs = 0
for l in range(2, 8):
    for v, w in combinations(range(1, 1 << l), 2):
        freq = [0]*4
        for r in range(1 << l):
            freq[((v & r).bit_count() % 2)*2 + ((w & r).bit_count() % 2)] += 1
        assert freq == [1 << (l-2)]*4
        pairs += 1
print("distinct mask pairs", pairs)

D = Q(7**7 * 5**5, 6**12)
C = D**12
assert 7 < C < Q(15, 2) < 8 < D**13
assert Q(61, 60)**72 * Q(5, 6)**12 < Q(1, 2)
for l in [2, 4, 8, 16, 32, 64, 128, 256, 512]:
    d = 12*(l+2)
    m = 12*d
    term = total = comb(m, 7*d)
    for j in range(7*d, m):
        term, rem = divmod(term*(m-j), j+1)
        assert rem == 0
        total += term
    assert term == 1
    q = Q(total, 1 << m)
    assert 1 <= (m+1)*(C**(l+2))*q <= m+1
    N = 2**l-1
    calls = (2**(l+1)-1)*2**l
    assert N*q < 1
    lower = calls * (N*q - comb(N, 2)*q*q)
    upper = calls * 2*N*q
    assert (8/C)**l / (4*C*C*(m+1)) <= lower <= upper
    print("l =", l, "m =", m, "expected extra calls, outward rounded",
          lower.numerator // lower.denominator, -(-upper.numerator // upper.denominator))
