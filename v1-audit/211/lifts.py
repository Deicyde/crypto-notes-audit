"""Integer mass and jet checks. Small primes test identities, not the size hypothesis."""
from collections import Counter
from fractions import Fraction
from itertools import product

Z = (0, 0, 0, 0)
E = (0, 0, 0, 1)


def mul(x, y, q):
    return tuple(sum(x[i] * y[s ^ i] for i in range(4) if i & s == i) % q
                 for s in range(4))


def project(law, pick):
    counts = Counter()
    for (x, y), weight in law.items():
        counts[x[0], y[0], (x, y)[pick]] += weight
    return counts


def scalar(q):
    jets = list(product(range(q), repeat=4))
    # Conditional on each starting pair with first component zero.
    actual = Counter({(x, Z): 1 for x in jets})
    actual.update({(Z, y): q**4 for y in jets if y != Z})
    variant = actual.copy()
    for x in jets:
        if x != Z and x[0] == 0:
            variant[x, Z] -= 1
            variant[x, E] += 1
            variant[Z, E] -= 1
            variant[Z, Z] += 1
    for law in (actual, variant):
        assert min(law.values()) >= 0 and sum(law.values()) == q**8
        assert all(mul(x, y, q) == Z for x, y in law)
    assert all(project(actual, i) == project(variant, i) for i in (0, 1))
    impossible = sum(w for (x, y), w in variant.items() if Z not in (x, y))
    bound = sum(w for (x, y), w in actual.items() if x != Z and x[0] == 0)
    assert impossible == bound == q**3 - 1
    # All starts with first component nonzero have Y=0 and keep the true law.
    return Fraction(q * impossible, (2*q - 1)*q**8)


def triples(q):
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y)) % q

    checked = 0
    for r, s, t in product(range(q), repeat=3):
        w = (r, s, t)
        if r:
            A, B = [(0, 1, 0), (0, 0, 1)], [(-s, r, 0), (-t, 0, r)]
        elif s:
            A, B = [(1, 0, 0), (0, 0, 1)], [(1, 0, 0), (0, -t, s)]
        else:
            A = B = [(1, 0, 0), (0, 1, 0)]
        assert len(set(A)) == len(set(B)) == 2
        assert all(dot(w, b) == 0 for b in B)
        for i, j in product(range(2), repeat=2):
            assert (dot(A[i], B[j]) != 0) == (i == j)
            jets = [mul((0, x, 0, 0), (0, y, 0, 0), q) for x, y in zip(A[i], B[j])]
            assert all(sum(c) % q == 0 for c in zip(*jets))
        checked += 1
    return checked


def slack(q):
    a = Fraction(q, 2*q - 1)
    r = 1 - a
    b = 1 - a + a/q**4
    need = 1 - Fraction(33, 32)*r
    assert r >= need
    assert b - need == r/32 - Fraction(q**3 - 1, q**3*(2*q - 1))
    assert a - need == r/32
    assert 192*(b - need) < 3 < 193*(b - need) < 193*(a - need)
    return float(193*(b - need) - 3)


for p in (2, 3, 5, 7, 11):
    print(f"p={p}: {triples(p)} starting triples, sharp scalar mass {scalar(p)}")
for q in (2**18, 3**12, 2**25):
    print(f"Q={q}: first step surplus after 193 blocks and loss of 3 = {slack(q):.9f}")
