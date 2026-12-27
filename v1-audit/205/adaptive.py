"""Exact symbolic and finite checks for the Note 205 matching-error equation."""
from itertools import product
from math import comb, prod
from fractions import Fraction as Q
import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# Blocks L and H have labels 0 and 1. Mode 0 switches from L to H after a 2.
# Mode 1 stays in H. The clean symbols are 0 and 3.
def groups(mode, answers):
    return [int(mode or 2 in answers[:i]) for i in range(3)]


def output(target, answers, e, t):
    y = [0]*4
    for c in (0, 3):
        if answers.count(c) == 3:
            y[c], y[1] = 1-e, e
            return y
        if answers.count(c) == 2:
            y[c] = 1
            return y
    if target == 0 and set(answers) <= {1, 2} and 2 in answers:
        y[1], y[2] = 1-t, t
    else:
        y[1] = 1
    return y


def rows(target, mode, vectors, e, t):
    ans = [0]*4
    for replies in product(range(4), repeat=3):
        mass = prod(vectors[j][x] for j, x in zip(groups(mode, replies), replies))
        if mass:
            for i, value in enumerate(output(target, replies, e, t)):
                ans[i] += mass * value
    return ans


def symbolic():
    a, r = sp.symbols('a r')
    e = 1-3*a**2
    t = (1-e)/(r**2+r*a+a**2)
    w = [[0, a, a-r, 0], [0, r, 0, 0]]
    root = e+(1-e)*r-r**3-4*a**3
    def tree(target, vectors):
        v = rows(target, 0, vectors, e, t)
        if target == 0:
            return v
        alt = rows(target, 1, vectors, e, t)
        return [(1-t)*x + t*y for x, y in zip(v, alt)]
    equations = 0
    for c, i in product((0, 3), (0, 1)):
        f = [int(j == c) for j in range(4)]
        clean = tree(i, [f, f])
        signed = tree(i, w)
        for j in range(4):
            assert sp.cancel(clean[j]-(1-e)*f[j]-e*int(j == 1)) == 0
            diff = sp.cancel(clean[j] + signed[j] - (1-e)*(f[j]+w[i][j]))
            # Clearing theta is legitimate for r >= a > 0.
            assert sp.cancel(diff - int(j == 1)*root) == 0
            equations += 1
    print(f"{equations} coordinate identities verified symbolically before setting the cubic to zero")


def finite():
    # All words with at most two corruptions, grouped by histograms in two
    # equal blocks. The three random positions are drawn with replacement.
    counts = {}
    for c in (0, 3):
        totals = [0, 0]
        cases = 0
        b = 16
        rows_by_block = {}
        for x in product(range(3), repeat=3):
            s = sum(x)
            if s > 2:
                continue
            h = list(x)
            h.insert(c, b-s)
            count = comb(b, s)*comb(s, x[0])*comb(s-x[0], x[1])
            rows_by_block[tuple(h)] = (s, count)
        for low, high in product(rows_by_block, repeat=2):
            i, n = rows_by_block[low]
            j, m = rows_by_block[high]
            if i+j > 2:
                continue
            cases += 1
            totals[int(i+j > 0)] += n*m
            vectors = [[Q(x,b) for x in hist] for hist in (low, high)]
            for target, mode in [(0, 0), (1, 0), (1, 1)]:
                for e in (Q(1,4), Q(1,3)):
                    # Success on 0 or 3 does not depend on the dummy-output coin.
                    v = rows(target, mode, vectors, e, 0)
                    assert sum(v) == 1 and v[c] >= 1-e
                    if i+j == 0:
                        assert v[c] == 1-e
                    else:
                        counts[e] = min(counts.get(e, 1), v[c])
        assert sum(totals) == sum(comb(2*b,j)*3**j for j in range(3))
        print(f"symbol {c}, {cases} histograms representing {sum(totals)} received words")
    print("Minimum success on corrupted words across the unmixed modes",
          ", ".join(f"{v} at e={e}" for e,v in counts.items()))


def isolate():
    # At e=1/3 the cubic is 1/3+2r/3-r^3-8 sqrt(2)/27.
    for k, sign in ((7424617106, 1), (7424617107, -1)):
        r = Q(k, 10**10)
        v = Q(1,3)+2*r/3-r**3
        assert v > 0 and sign*(v*v-2*Q(8,27)**2) > 0
    print("At e=1/3 the optimal radius is strictly between 0.7424617106 and 0.7424617107")


symbolic()
finite()
isolate()
