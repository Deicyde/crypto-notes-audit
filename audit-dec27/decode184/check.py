"""Exact finite tests of decoder steps. No numerical approximations or third-party packages."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def product16(a, b):
    # GF(16) with x^4 + x + 1 = 0.
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & 16:
            a ^= 19
        b >>= 1
    return result


F = range(16)
times = [[product16(a, b) for b in F] for a in F]
inv = [0] + [times[a].index(1) for a in F if a]


def mul(*values):
    r = 1
    for v in values:
        r = times[r][v]
    return r


def horner(coeffs, t):
    y = 0
    for c in reversed(coeffs):
        y = times[y][t] ^ c
    return y


def rule(ts):
    weights = [0]*16
    for t in ts:
        w = 1
        for u in ts:
            if t != u:
                w = mul(w, u, inv[t ^ u])
        weights[t] = w
    for power in range(10):
        result = 0
        for t in ts:
            result ^= times[weights[t]][mul(*([t]*power))]
        assert result == int(power == 0)
    return weights


def predictions():
    # Ordered offsets and all nonzero directions give each unordered
    # ten-point subset the same multiplicity on the one-dimensional line.
    rows = [rule(t) for t in combinations(range(1, 16), 10)]
    original = [horner([7, 0, 3, 11, 1, 2, 5, 15, 7, 14], t) for t in F]
    recovered = 0
    for changed in F:
        for error in range(1, 16):
            table = original[:]
            table[changed] ^= error
            for x in F:
                # Use linearity and the checked monomial identities above.
                votes = Counter(original[x] ^ times[w[x ^ changed]][error] for w in rows)
                assert votes[original[x]] * 2 < len(rows) or x == changed
                assert all(votes[b] < votes[original[x]] for b in votes if b != original[x])
                if error == 1 and changed == 0:
                    direct = Counter()
                    for w in rows:
                        y = 0
                        for t, c in enumerate(w):
                            y ^= times[c][table[x ^ t]]
                        direct[y] += 1
                    assert direct == votes
            recovered += 1
    print(f"GF(16): {len(rows)} degree-9 rules, {recovered} single-symbol corruptions fully corrected")


def solve(rows, n):
    # Equations over GF(16). Set free coefficients to zero.
    A = [row[:] for row in rows]
    pivot = {}
    for j in range(n):
        i = next((i for i in range(len(pivot), len(A)) if A[i][j]), None)
        if i is None:
            continue
        p = len(pivot)
        A[i], A[p] = A[p], A[i]
        scale = inv[A[p][j]]
        A[p] = [times[scale][a] for a in A[p]]
        for k in range(len(A)):
            if k != p:
                A[k] = [a ^ times[A[k][j]][b] for a, b in zip(A[k], A[p])]
        pivot[j] = p
    assert all(any(row[:-1]) or not row[-1] for row in A)
    answer = [A[pivot[j]][-1] if j in pivot else 0 for j in range(n)]
    for row in rows:
        z = row[-1]
        for a, b in zip(answer, row):
            z ^= times[a][b]
        assert z == 0
    return answer


def certificates():
    # On the common184 diagonal slice (tI,tI,b), b=00, c=11, input=10,
    # unused=01. The common extension is the first diagonal entry.
    left = [[], []]
    shifts = []
    for t in F:
        lb = mul(1 ^ t, 1 ^ t)
        left[0].append(mul(lb, lb, t, t))
        left[1].append(0)
        shifts.append(mul(t, t) ^ t)
    polys = []
    for phi in left:
        A = [[mul(shifts[t], *([t]*j)) for j in range(10)] + [phi[t]] for t in F]
        polys.append(solve(A, 10))
    for i, coeffs in enumerate(polys):
        values = [mul(shifts[t], horner(coeffs, t)) for t in F]
        assert values == left[i]
        assert sum(x != y for x, y in zip(values, left[1-i])) == 14
    print("GF(16): two degree-at-most-9 certificates on one diagonal line, 14/16 equations disagree")


def signs():
    # All Boolean quadratics on two bits, encoded by 1,x,y,xy coefficients.
    # A symbol gives an evaluation word indexed by the 16 quadratics.
    chars = []
    for u in range(4):
        x, y = u & 1, u >> 1
        features = 1 | (x << 1) | (y << 2) | ((x & y) << 3)
        chars.append(sum(((a & features).bit_count() % 2) << a for a in range(16)))
    assert all((a ^ b).bit_count() == 8 for a, b in combinations(chars, 2))
    first_wrong = 16
    for observed in range(2**16):
        distances = [min(d, 16-d) for d in ((observed ^ word).bit_count() for word in chars)]
        for i, d in enumerate(distances):
            if any(j != i and v == min(distances) for j, v in enumerate(distances)):
                assert d >= 4
                first_wrong = min(first_wrong, d)
    assert first_wrong == 4
    print("Nearest signed evaluation: 65536 observations against all 4 symbols, first ambiguous distance 4/16")


def bounds():
    k, g = 5610, Q(1, 2**63)
    for j in (23, 24, 91, 127):
        ell, q = 2**j, 4**j
        assert max(Q(5, ell), Q(1, q-1)) <= Q(1, 2**20)
        assert Q(3, 80) - Q(1, 160) == Q(1, 32)
        assert Q(1, 2**40) / Q(1, 32)**2 == Q(1, 2**30)
        assert (1-Q(2*ell+13, q))/8 - Q(1, 2**52) > Q(12499997, 100000000)
        assert (1-Q(18, q))*(1-Q(1, q)) - Q(2, 2**17) > Q(999984, 10**6)
        if j >= 91:
            assert k*k*Q(5, 2*ell) <= g/2
        for s in (12, 31, 100, 200):
            r = (s-2)//4
            # Exact large binomial by falling products, without a C-size argument.
            M = ell**5 * s
            choose = 1
            for i in range(1, r+1):
                choose = choose*(M-i+1)//i
            assert s <= 8*r and 4*r+2 <= s
            assert choose*q**r <= q**(4*r)
            assert 11*choose*q**r*2**52 < q**s
            assert choose == comb(M, r)
    assert (1+Q(1,2**93))*(1+Q(1,2**96))*(1-Q(1,2**92)) < 1
    assert k*(k//2+1)+2 < 2**24 and 3*k*k < 2**27
    assert 1024*g == Q(1, 2**53)
    print("Exact bounds: 4 exponents, 16 generator-ball sizes, both cut margins, rejection < 2^-53")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    predictions()
    certificates()
    signs()
    bounds()
