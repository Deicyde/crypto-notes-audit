"""Exact checks on the mean correlation of repeated-label instances."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random


def parity(a, b):
    return (a & b).bit_count() % 2


def optimum(w, k):
    # Dualize the absolute values, then maximize over all predictors pointwise.
    # Distinct signs up to a global sign. Walsh entries are left unnormalized.
    n = 1 << k
    m = 1 << w
    weights = [(m+1)**(k-i.bit_count()) * (m-1)**i.bit_count() for i in range(n)]
    best = hits = 0
    for tail in product((-1, 1), repeat=n-1):
        z = [1, *tail]
        a = 1
        while a < n:
            for i in range(n):
                if i & a:
                    z[i-a], z[i] = z[i-a]+z[i], z[i-a]-z[i]
            a *= 2
        score = sum(x*abs(y) for x, y in zip(weights, z))
        if score > best:
            best, hits = score, 0
        hits += score == best
    return F(best, n*(2*m)**k), hits


def actual_two_bits():
    # All 4! permutations on [0,0,2,3] and all 4^8 choices of Y,Z.
    inputs = list(product(range(4), repeat=4))
    seen = {}
    for pi in permutations(range(4)):
        keys = tuple((0, 0, 2, 3)[pi.index(j)] for j in range(4))
        ref = tuple(j for j, a in enumerate(keys) if not a) + (keys.index(2), keys.index(3))
        signed = [0, 0]
        common = 0
        for z in inputs:
            zs = [z[i] for i in ref]
            for y in inputs:
                p = parity(y[0] ^ y[1], zs[0] ^ zs[1])
                true = sum(parity(a, z[pi[i]]) for i, a in enumerate(y)) % 2
                common += (-1)**(true ^ ((y[0] ^ z[0] ^ z[1]) & 1))
                base = sum(parity(a, b) for a, b in zip(y, zs)) % 2
                assert true == base ^ (p * (pi[0] > pi[1]))
                signed[p] += (-1)**(true ^ base)
        assert common == (-1 if pi[0] < 2 else 1)*256
        orientation = int(pi[0] > pi[1])
        assert signed == [40960, (-1)**orientation * 24576]
        seen.setdefault(keys, set()).add(orientation)
    assert len(seen) == 12 and all(v == {0, 1} for v in seen.values())
    print("w=2: identical labels, signed correlation is +/- 1/256 by half, averaging to zero")
    print("w=2: 12 observed label orders, 24 permutations, 1572864 full inputs with hidden permutations")


class Gates:
    """Use only Boolean gates on two bits, counting each invocation."""
    def __init__(self):
        self.cost = 0

    def gate(self, a, b, op):
        self.cost += 1
        return (a & b, a | b, a ^ b, a & (1-b), 1-a)[op]

    def fold(self, values, op):
        it = iter(values)
        v = next(it)
        for u in it:
            v = self.gate(v, u, op)
        return v

    def part(self, labels, y, z):
        width = 4
        rows = range(16)
        send = [[] for i in rows]
        seen = 0
        for lab in labels:
            bits = [(lab >> j) & 1 for j in range(width)]
            neg = [self.gate(a, 0, 4) for a in bits]
            for i in (0, *range(2, 16)):
                match = self.fold((bits[j] if i >> j & 1 else neg[j] for j in range(width)), 0)
                if i:
                    send[i].append(match)
                else:
                    send[0].append(self.gate(match, seen, 3))
                    send[1].append(self.gate(match, seen, 0))
                    seen = self.gate(seen, match, 1)
        data = [[self.fold((self.gate(send[i][a], (z[a] >> j) & 1, 0) for a in rows), 1)
                 for j in range(width)] for i in rows]
        base = self.fold((self.gate((y[i] >> j) & 1, data[i][j], 0)
                          for i in rows for j in range(width)), 2)
        delta = self.fold((self.gate(self.gate(y[0] >> j & 1, y[1] >> j & 1, 2),
                                    self.gate(data[0][j], data[1][j], 2), 0)
                           for j in range(width)), 2)
        return base, delta


def circuit():
    # One joint two-list circuit. Cover every pair of destinations for the tied records.
    rng = Random(72)
    for first, second in combinations(range(16), 2):
        c = Gates()
        out, delta = [], []
        for u, v in [(first, second), (15-second, 15-first)]:
            tail = [i for i in range(16) if i not in (u, v)]
            rng.shuffle(tail)
            ref = [u, v, *tail]
            labels = [(0, 0, *range(2, 16))[ref.index(j)] for j in range(16)]
            y, z = [[rng.randrange(16) for i in range(16)] for _ in range(2)]
            b, h = c.part(labels, y, z)
            out.append(b)
            delta.append(h)
            for flip in (0, 1):
                pi = ([v, u] if flip else [u, v]) + tail
                assert b ^ (flip & h) == sum(parity(y[i], z[pi[i]]) for i in range(16)) % 2
        guess = c.gate(c.gate(*out, 2), c.gate(*delta, 0), 2)
        assert guess == out[0] ^ out[1] ^ (delta[0] & delta[1])
        assert c.cost == 5919 < 4**3 * 2 * 4 * 16
    print("w=4: both orientations at all 120 tie locations per list, 5919 binary gates, budget 8192")


actual_two_bits()
circuit()
p = F(sum(parity(x ^ y, z ^ t) == 0 for x, y, z, t in product(range(16), repeat=4)), 16**4)
assert p == F(17, 32)
raw = [sum((-1)**((i & j) ^ (a & i) ^ (b & j))*p**(2-i-j)*(1-p)**(i+j)
           for i, j in product(range(2), repeat=2)) for a, b in product(range(2), repeat=2)]
assert sum(map(abs, raw))/4 == F(1, 2) and sum(raw)/4 == p*p
print('w=4: joint signed correlations', *(str(x) for x in raw))
for w, k in [(2, 1), (2, 2), (4, 1), (4, 2), (4, 4), (8, 4)]:
    best, hits = optimum(w, k)
    assert best == (F(2**w+1, 2**(w+1)) if k == 1 else F(1, 2**(k//2)))
    print(f'w={w} k={k} optimum={best} maximizing sign tables up to negation={hits}')
for w in [8, 16, 32, 64, 128]:
    assert (1 + F(1, 2**w))**w - 1 <= F(1, 2**(w//2))
print('Even-pair certificate checked through w=128.')
