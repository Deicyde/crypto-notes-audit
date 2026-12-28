"""Exact finite probes for Note 210. Run as python3 -I -B check.py.

A phase table with entries z and modulus m represents exp(2 pi i z / m).
All differences use the source convention f(x+h) times conjugate f(x).
These finite tests neither prove a uniform inverse theorem nor optimize phases.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

if not __debug__:
    raise SystemExit("Run with assertions enabled")


class Space:
    def __init__(self, p, n):
        self.p, self.n = p, n
        self.X = list(product(range(p), repeat=n))
        ix = {x: i for i, x in enumerate(self.X)}
        self.G = range(len(ix))
        self.add = [[ix[tuple((a + b) % p for a, b in zip(x, y))]
                     for y in self.X] for x in self.X]

    def diff(self, f, h):
        return tuple(f[y] - f[x] for x, y in enumerate(self.add[h]))

    def derivatives(self, f, r, prefix=()):
        if not r:
            yield prefix, f
        else:
            for h in self.G:
                yield from self.derivatives(self.diff(f, h), r - 1, prefix + (h,))


def integrals(V, r, exhaustive):
    """Compare candidate antiderivatives to ordered, multilinear tensor evaluation."""
    p, n = V.p, V.n
    m = 2**r if p == 2 else 9 if (p, r) == (3, 3) else p
    def key(t):
        return tuple(sorted(set(t) if p == 2 else t))
    keys = sorted({key(t) for t in product(range(n), repeat=r)})
    ordered = [(keys.index(key(t)), t) for t in product(range(n), repeat=r)]
    def term(j, x):
        t = keys[j]
        if p == 2:
            return (m // 2**(r - len(t) + 1)) * prod(x[i] for i in t)
        if (p, r) == (3, 3):
            if t[0] == t[2]:
                return -x[t[0]]
            fac = prod(factorial(t.count(i)) for i in set(t))
            return 3 * pow(fac, -1, p) * prod(x[i] for i in t)
        # Evaluate T(x,...,x) / r! in the field on a single coefficient.
        return pow(factorial(r), -1, p) * sum(
            prod(x[i] for i in s) for k, s in ordered if k == j)
    basis = [[term(j, x) for j in range(len(keys))] for x in V.X]
    linear = {}
    for h in product(V.G, repeat=r):
        row = [0] * len(keys)
        for j, t in ordered:
            row[j] += prod(V.X[a][i] for a, i in zip(h, t))
        linear[h] = row
    def dot(c, row):
        return sum(a * b for a, b in zip(c, row))
    coeff = (product(range(p), repeat=len(keys)) if exhaustive else
             (tuple(int(i == j) for i in range(len(keys))) for j in range(len(keys))))
    count = 0
    for c in coeff:
        phase = tuple(dot(c, row) % m for row in basis)
        for h, values in V.derivatives(phase, r):
            wanted = (m // p) * (dot(c, linear[h]) % p)
            assert all(z % m == wanted for z in values)
        count += 1
    kind = "all admissible" if exhaustive else "basis only"
    print(f"F{p}^{n}, order {r} | {count} tensors ({kind}) | {count * len(V.G)**(r+1)} evaluations")
    return tuple(sum(row) % m for row in basis), m


def repeated():
    # Independently determine the binary constraint, without support compression.
    V = Space(2, 3)
    keys = list(combinations_with_replacement(range(3), 3))
    masks = set()
    for a, b in product(V.X, repeat=2):
        mask = 0
        for i, j, k in product(range(3), repeat=3):
            if a[i] * b[k] * (a[j] ^ b[j]):
                mask ^= 1 << keys.index(tuple(sorted((i, j, k))))
        masks.add(mask)
    accepted = 0
    for c in range(2**len(keys)):
        repeated_ok = all((c & mask).bit_count() % 2 == 0 for mask in masks)
        support_ok = all(((c >> i) ^ (c >> j)) & 1 == 0
                         for i, t in enumerate(keys) for j, s in enumerate(keys)
                         if set(t) == set(s))
        assert repeated_ok == support_ok
        accepted += int(repeated_ok)
    assert accepted == 128
    print("F2^3 | repeated-direction test accepts exactly 128 of 1024 symmetric tritensors")
    V = Space(3, 1)
    wrong = dict(V.derivatives((0, 1, 2), 3))[1, 1, 1]
    assert all(z % 9 == 6 for z in wrong)
    print("F3 | +digit/9 gives -1/3 at (1,1,1), detecting a reversed sign")


def splitting(V):
    # Use unreduced signed integer differences to check all translates exactly.
    raw = tuple((37 * x**3 + x + 4) % 19 for x in V.G)
    table = dict(V.derivatives(raw, 3))
    for a, b in product(V.G, repeat=2):
        if V.p == 2:
            assert table[a, a, b] == table[a, b, b]
        if V.p == 3:
            first = V.diff(raw, a)
            assert table[a, a, a] == tuple(-3 * first[x] for x in V.add[a])
    total = 0
    for h, target in table.items():
        for a in table:
            b = tuple(V.add[s].index(t) for s, t in zip(a, h))
            result = [0] * len(V.G)
            for use_a in product((0, 1), repeat=3):
                shift = 0
                for z, use in zip(b, use_a):
                    if use:
                        shift = V.add[shift][z]
                term = table[tuple(s if use else t for use, s, t in zip(use_a, a, b))]
                for x, y in enumerate(V.add[shift]):
                    result[x] += term[y]
            assert tuple(result) == target
            total += len(V.G)
    print(f"F{V.p}^{V.n} | eight translated factors, {total} split/base cases")


def centered(x, m):
    return m // 2 - (m // 2 - x) % m  # (-m/2, m/2]


def correction(V, r):
    # Perturbed symmetric phases, not claimed to be nearest phases for any f.
    # Grid ticks replace turns in R/Z. Compute |V| times beta to avoid division.
    G, plus, p = V.G, V.add, V.p
    m, N = p * 1000003, len(G)
    def target(h):
        return (sum(prod(V.X[a][i] for a in h) for i in range(V.n)) % p) * (m // p)
    def noise(h):
        return (sum((i + 3) * (a + 1)**2 for i, a in enumerate(sorted(h))) % 67) - 33
    lam = {h: (target(h) + noise(h)) % m for h in product(G, repeat=r)}
    chi = {}
    wraps = triples = 0
    for rest in product(G, repeat=r-1):
        d = {}
        for a, b in product(G, repeat=2):
            raw = lam[(a,) + rest] + lam[(b,) + rest] - lam[(plus[a][b],) + rest]
            d[a, b] = centered(raw, m)
            wraps += int(raw != d[a, b])
            assert 7 * 100 * abs(d[a, b]) <= 3 * m  # chord <= arc, 2 pi < 7
        for a, b, c in product(G, repeat=3):
            assert d[a, b] + d[plus[a][b], c] == d[b, c] + d[a, plus[b][c]]
            triples += 1
        beta = [sum(d[a, c] for c in G) for a in G]
        for a, b in product(G, repeat=2):
            assert N * d[a, b] == beta[a] + beta[b] - beta[plus[a][b]]
        for a in G:
            h = (a,) + rest
            chi[h] = (N * lam[h] - beta[a]) % (N * m)
            assert chi[h] == N * target(h)
    for h in chi:
        assert chi[h] == chi[tuple(sorted(h))]
        for j, a in enumerate(h):
            def replace(x):
                return h[:j] + (x,) + h[j+1:]
            for b in G:
                assert (chi[h] + chi[replace(b)] - chi[replace(plus[a][b])]) % (N * m) == 0
    assert wraps and any(chi[h] != N * lam[h] for h in chi)
    return triples, wraps


def wrapped_control():
    lam = (0, 0, 2)
    def d(a, b):
        return centered(lam[a] + lam[b] - lam[(a+b) % 3], 7)
    assert d(1, 1) + d(2, 2) - d(1, 2) - d(1, 0) == -7
    print("F3 | large-defect control (0,0,2)/7 violates the real cocycle by one turn")


def gaussian(V, f, L):
    # Gaussian integer numerators with a common denominator L. The cubic phase
    # cancels exactly from the fourth difference and from its own correlation.
    N = len(V.G)
    def diff(z, h):
        return tuple((a*c + b*d, b*c - a*d)
                     for (a, b), (c, d) in zip((z[y] for y in V.add[h]), z))
    def square_sum(z):
        return sum(a for a, _ in z)**2 + sum(b for _, b in z)**2
    assert all(a*a + b*b <= L*L for a, b in f)
    real = imag = squares = 0
    for a, b, c in product(V.G, repeat=3):
        z = diff(diff(diff(f, a), b), c)
        squares += square_sum(z)
        for h in V.G:
            for x, y in diff(z, h):
                real += x
                imag += y
    assert imag == 0 and real == squares
    t16 = Q(real, N**5 * L**16)
    A2 = Q(square_sum(f), (N * L)**2)
    assert 0 <= t16 - A2**8 <= 3**16 * (1 - A2)**2
    assert t16 >= 1 - Q(1, 2**36)
    assert A2 >= (1 - C * (1 - t16))**2  # choose delta=t^16 <= t
    return t16, A2


def near(V, phase, m):
    # All coefficients equal one in the integrated cubic. Check exact degree 3.
    thirds = dict(V.derivatives(phase, 3))
    assert any(z[0] % m for z in thirds.values())
    assert all(len({w % m for w in z}) == 1 for z in thirds.values())
    N = len(V.G)
    assert gaussian(V, [(1, 0)] * N, 1) == (1, 1)
    K, S = 2**25, 2**46
    unit = [(K*K - 1, 2*K)] + [(K*K + 1, 0)] * (N-1)
    ut, ua = gaussian(V, unit, K*K + 1)
    attenuated = [(a*S, b*S) for a, b in unit]
    attenuated[1] = ((K*K + 1) * (S - 1), 0)
    ft, fa = gaussian(V, attenuated, S * (K*K + 1))
    assert 0 < 1 - ut <= 2 * (1 - ft)
    assert Q(1, N*S) <= 1 - ft
    assert ut > ua**8 and ft > fa**8
    st, sa = gaussian(V, [(S - 1, 0)] * N, S)
    assert st == sa**8 == Q(S - 1, S)**16
    print(f"F{V.p}^{V.n} | cubic mod {m}, {N**5} cubes per test | exact, unit perturbation, attenuated, scaled")


def triples(p):
    count = 0
    for a, b, c in combinations(product((0, 1), repeat=4), 3):
        x = [j - i for i, j in zip(a, b)]
        y = [j - i for i, j in zip(a, c)]
        assert any((x[i] * y[j] - x[j] * y[i]) % p for i, j in combinations(range(4), 2))
        count += 1
    assert count == 560


C = (3456**2 // 2 + 1) * 16
assert C == 95551504 < 2**36
assert 16 * 6**2 * 100 < 2**16
print(f"Rounding input at most 576/65536 < 1/100 | linear constant {C} < 2^36")
repeated()
for p, n in ((2, 3), (3, 2), (5, 1)):
    V = Space(p, n)
    for r in (1, 2, 3):
        phase, m = integrals(V, r, True)
    near(V, phase, m)
    triples(p)
    tests = [correction(V, r) for r in (1, 2, 3)]
    print(f"F{p}^{n} | orders 1-3, {sum(t for t, _ in tests)} cocycles, {sum(w for _, w in tests)} recentered defects")
print("F2, F3, F5 | all 560 triples of distinct binary cube vertices affinely independent in each field")
integrals(Space(3, 3), 3, False)
integrals(Space(5, 2), 3, False)
splitting(Space(2, 2))
splitting(Space(3, 1))
wrapped_control()
print("All finite checks passed with exact arithmetic.")
