"""Note 204. Exact finite checks, standard library only. Run python3 -B check.py."""
from fractions import Fraction as F
from itertools import combinations
from math import comb

# Unlike the original constant-function check, group all subsets by their
# character, and test every shortest representative, including ties.
spaces = {frozenset([0])}
for v in range(1, 16):
    spaces |= {W | frozenset(x ^ v for x in W) for W in spaces}
assert len(spaces) == 67
for d in range(1, 5):
    fails = constants = 0
    for W in spaces:
        classes = {}
        signs = {s: tuple((-1) ** ((x & s).bit_count() % 2) for x in W) for s in range(16)}
        for s, chi in signs.items():
            if s.bit_count() <= d:
                classes.setdefault(chi, []).append(s)
        dual = [s for s in range(1, 16) if signs[s] == signs[0]]
        guard = all(s.bit_count() > 2*d for s in dual)
        constant_fails = any(s.bit_count() <= d for s in dual)
        assert constant_fails == (len(classes[signs[0]]) > 1)
        bad = False
        for chi, sets in classes.items():
            if len(sets) == 1:
                continue
            bad = True
            # A=(1+chi)/2. At each coordinate absent from a chosen
            # representative its one-character influence is zero.
            values = [(1 + b) // 2 for b in chi]
            weights = {s: F(sum(u*b for u, b in zip(values, signs[s])), len(W))**2
                       for s in signs if s.bit_count() <= d}
            smallest = min(s.bit_count() for s in sets)
            for chosen in sets:
                if chosen.bit_count() == smallest:
                    assert any(not (chosen >> i & 1) and
                               sum(t for s, t in weights.items() if s >> i & 1) >= F(1, 4)
                               for i in range(4))
        assert bad == (not guard)
        fails += bad
        constants += constant_fails
    print(f"length 4, d={d}: guard failures {fails}/67, detected by constants {constants}, by characters {fails}")


# Each position is a five-bit vector. A word is a bit mask on the 32 positions.
N = 32
D = range(N)
all_bits = (1 << N) - 1


def parity(mask):
    return mask.bit_count() % 2


def mask(positions):
    return sum(1 << z for z in positions)


def affine(a, b):
    return mask(z for z in D if parity(a & z) ^ b)


V = {affine(a, b) for a in D for b in (0, 1)}
M = len(V)
assert M == 64 and {0, all_bits} <= V
basis = [all_bits] + [affine(1 << i, 0) for i in range(5)]


def syndrome(x):
    return tuple(parity(x & c) for c in basis)


dual_counts = []
for r in range(1, 5):
    dual_counts.append(sum(not any(syndrome(mask(S))) for S in combinations(D, r)))
assert dual_counts == [0, 0, 0, 1240]
print("affine space size", M, "dual word counts at weights 1..4", dual_counts)

# Every nonzero linear form is a surjective one-bit hash. Check every pullback.
hashes = [(affine(a, 1), affine(a, 0)) for a in range(1, N)]
for left, right in hashes:
    assert left ^ right == all_bits and left.bit_count() == right.bit_count() == 16
    assert {0, left, right, left ^ right} <= V
pairs = {sum(parity(mask(pair) & right) for _, right in hashes)
         for pair in combinations(D, 2)}
assert pairs == {16}
print("every pair separated by 16/31 hashes, every triple by 0/31")

# All odd counts factor through the syndrome because each bucket belongs to V.
# Representatives of every syndrome therefore suffice, without a 2**32 loop.
reps = [0] + [1 << z for z in D] + [1 | (1 << z) for z in range(1, N)]
assert len({syndrome(x) for x in reps}) == 2 ** len(basis)
means = []
for x in reps:
    means.append(F(sum(parity(x & b) for buckets in hashes for b in buckets), len(hashes)))
assert means == [0] + [1] * N + [F(32, 31)] * (N - 1)
print("mean odd counts in all 64 syndrome classes: 0 once, 1 x 32, 32/31 x 31")

# A is the indicator of the zero word. Evaluate the low part by direct
# summation over the empty set and the 32 distinct singleton characters.
terms = [0] + [1 << z for z in D]
coeff = {t: F(sum((f == 0) * (-1) ** parity(f & t) for f in V), M) for t in terms}
assert set(coeff.values()) == {F(1, 64)}
low = {f: sum(coeff[t] * (-1) ** parity(f & t) for t in terms) for f in V}
weight = sum(c * c for c in coeff.values())
assert weight == sum(p*p for p in low.values()) / M == F(33, 4096)
eps = F(3, 8)
assert F(1, M) == eps**2 / 9 and weight > eps / M
print("low weight", weight, "vs weakened expansion lemma bound", eps / M)

# A bucket's cube influence is the average squared half-difference with its
# flip. Square that average before taking the mean over all affine translates.
observed = set()
for buckets in hashes:
    shifts = (0, buckets[0], buckets[1], all_bits)
    assert all(f ^ t in V for f in V for t in shifts)
    for y, b in enumerate(buckets):
        direct = []
        for f in V:
            h = [low[f ^ t] for t in shifts]
            influence = sum(((h[x] - h[x ^ (1 << y)]) / 2) ** 2 for x in range(4)) / 4
            direct.append(influence**2)
        expected_square = sum(direct) / M
        bucket_weight = sum(coeff[t] ** 2 for t in terms if parity(t & b))
        observed.add((bucket_weight, expected_square, 9 * bucket_weight**2))
assert observed == {(F(1, 256), F(16, 65536), F(9, 65536))}
print("all 62 buckets: expected squared influence 16/65536 vs weakened bound 9/65536")

# For w = 2t, the packing fraction is increasing in t. Check the first
# admissible even weight using integer comparisons only (a necessary bound).
def first_weight(k, gamma):
    def possible(t):
        return 2**k * comb(t, k) * gamma.denominator >= (
            gamma.denominator - gamma.numerator) * comb(2*t, k)

    lo, hi = k - 1, k
    while not possible(hi):
        hi *= 2
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if possible(mid):
            hi = mid
        else:
            lo = mid
    assert possible(hi) and not possible(hi - 1)
    return 2 * hi


for gamma, expected in ((F(1, 2), 7242), (F(1, 10), 47082)):
    w = first_weight(100, gamma)
    assert w == expected
    print("k=100, gamma", gamma, "first even weight allowed by pairing", w,
          "Hamming radius", w // 2 - 1)
