"""Finding 59, exact Boolean-cube check. No source checkout or packages needed."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run without -O so assertions remain enabled.")


def coefficients(values, n):
    # Recover all multilinear coefficients by finite differences.
    v = list(values)
    for i in range(n):
        b = 1 << i
        for u in range(1 << n):
            if u & b:
                v[u] -= v[u ^ b]
    return {m: a for m, a in enumerate(v) if a}


def degree(c):
    return max((m.bit_count() for m in c), default=-1)


def check(k):
    n, m = 4*k + 2, 70
    x = 1
    ys = ((1 << k) - 1) << 1
    zs = ((1 << (k-1)) - 1) << (k+1)
    rs = ((1 << (2*k+2)) - 1) << (2*k)
    assert (x | ys | zs | rs) == (1 << n) - 1
    points = range(1 << n)
    tally = 1 << n
    bits = [1 << i for i in range(n)]
    lifetime = {i: 3 if i == x else 2 if i & ys else 1 for i in bits}
    assert sum(lifetime.values()) == 5*k+4
    U = [sum(i for i in bits if lifetime[i] >= 1+c) for c in range(4)]
    assert U == [tally-1, x | ys, x, 0]

    def durable(s):
        return min((s & U[c]).bit_count() + k*(c-1) for c in (1, 2, 3))

    def score(s):
        return s.bit_count() + durable(s)

    def growth(s, free):
        return F(len({u & ~free for u in s}) * (1 << free.bit_count()), len(s))

    def evaluate(u, extra):
        h, y, z, r = (u & ys == 0), (u & ys == ys), (u & zs == zs), (u & rs == rs)
        return h + (u & x)*z*(1+y) + z*r + extra*(u & x)*h

    union = {u for u in points if u & ys == 0 or u & zs == zs}
    cert = [int(u & ys == 0) + (u & zs == zs) for u in points]
    assert {u for u in points if cert[u]} == union
    assert degree(coefficients(cert, n)) == k <= 3*k
    results = []
    for extra in (0, 1):
        v = [evaluate(u, extra) for u in points]
        q = coefficients(v, n)
        B = {u for u in points if v[u]}
        assert v[0] and degree(q) == 3*k+1 and 20*degree(q) <= k*m
        # The restriction is nonzero only at the all-ones assignment to Z,R.
        assert {u for u in B if u & (x | ys) == ys} == {ys | zs | rs}
        S = x | ys | zs
        assert S in q and score(S) == max(map(score, q)) == 3*k + 1
        assert durable(S) == k+1 and S.bit_count() < durable(S)+k
        # At b=1 differentiation can use only x or the empty set.
        dx = [v[u | x] - v[u & ~x] for u in points]
        derivative = {u for u in points if dx[u]}
        assert degree(coefficients(dx, n)) == 2*k-1
        assert derivative == (union if extra else {u for u in points if u & zs == zs})
        assert B | derivative == union
        # The maximum D for W is min over c >= 2. All c >= 3 have U_c empty.
        top = {w: min((w & U[c]).bit_count()+k*(c-1) for c in (2, 3)) for w in (0, x)}
        assert top == {0:k, x:k+1}
        ds = range(max(top.values()) - 2*k + 1, max(top.values())+1)
        paper, lean = [], []
        for d in ds:
            ws = {w for w in top if top[w] >= d}
            support = union if 0 in ws else derivative
            growth_ratio = growth(support, U[1] ^ U[2])
            if all((degree(q) if w == 0 else 2*k-1) <= 3*k for w in ws):
                paper.append(growth_ratio)
            # All unions have certificates checked above. Repeated indices
            # after shifting and clipping do not affect a maximum.
            lean.append(growth_ratio)
        assert len(paper) == 1
        xp, xl = max(paper), max(lean)
        assert xl == F(2**(2*k), 3*2**k - 2)
        assert xp == (xl if extra else 1)
        # At b=2 only the empty derivative remains. No variable dies later.
        assert U[3] == 0 and degree(q) <= 6*k
        x2 = growth(B, U[2])
        assert x2 == F(len(union), len(B))
        lower = [F(1, 2**(k-1)) / (a * x2) for a in (xp, xl)]
        assert max(lower) <= F(len(B), tally)
        results.append((B, xp, xl, x2, lower))
    assert results[0][0] == results[1][0]
    B, xp, xl, x2, lower = results[0]
    print(f"k={k}, cube={tally}, support={len(B)}, union={len(union)}, winning score={score(S)}")
    print(f"  Q: paper X1={xp}, Lean X1={xl}, both X2={x2}")
    print(f"  Paper/Lean guarantees: {lower[0]}, {lower[1]}. Actual: {F(len(B), tally)}")
    print(f"  Q + xH: same support, both X1={results[1][1]}")
    if k == 2:
        assert lower == [F(451, 1280), F(451, 2048)]
        assert 1 - lower[1]/lower[0] == F(3, 8)
        assert F(3, 2) * F(1, 9) + F(1, 36) == F(7, 36) < (1-F(1, 2**25))**2


for k in (2, 3, 4):
    check(k)
