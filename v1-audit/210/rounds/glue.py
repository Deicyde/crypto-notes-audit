"""Exact binary orbit check for Glue.md. No matrices of order N have to be stored."""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter

N = 2**18
eps = Q(1, 60)
T = Q((N-1)*(N-2), N*N)
rho = 3*T


def triples(xs=(), size=1, weight=1):
    # Index 0 is the zero vector. Add an old vector, or a new basis direction.
    if len(xs) == 3:
        yield xs, weight
    else:
        for y in range(size):
            yield from triples(xs+(y,), size, weight)
        yield from triples(xs+(size,), size*2, weight*(N-size))


def e(x):
    return 1 << x if x else 0


def discrepancy(a, b):
    return e(a) ^ e(b) ^ e(a ^ b)


def cut(a, c):
    # Bit mask of input coordinates sent to e_a. Other inputs are killed.
    if a == c or a == 0:
        return 0
    return e(a) | e(a ^ c)


def estimate(a, c, t):
    count = (discrepancy(a, c) & cut(a, c) & cut(a, t)).bit_count()
    return e(a) if count % 2 else 0


def reduce_mod(v, basis):
    for w in basis:
        v = min(v, v ^ w)
    return v


def echelon(rows):
    pivots = []
    for v in rows:
        v = reduce_mod(v, pivots)
        if v:
            pivots.append(v)
            pivots.sort(reverse=True)
    return pivots


def loss(a, b, c):
    # A linear map on each of U, V, W is specified on each coordinate.
    # For a shared coordinate, the differences of its prescribed images
    # generate exactly the individual relation losses over F_2.
    U, V, W = discrepancy(a, b), discrepancy(a, c), discrepancy(b, c)
    differences = []
    for i in range(1, 8):
        z = e(i)
        answers = []
        if U & z:
            answers.append(z)
        if V & z:
            answers.append(e(a) if cut(a, c) & z else 0)
        if W & z:
            answers.append(0)
        differences.extend(x ^ y for x, y in combinations(answers, 2))
    return echelon(differences)


def tensor_zero(diag, X, Y):
    # Reduce each e_i tensor e_i modulo both bases and add the results.
    rows = [0]*8
    for i in range(1, 8):
        if diag & e(i):
            x, y = reduce_mod(e(i), X), reduce_mod(e(i), Y)
            for j in range(1, 8):
                if x & e(j):
                    rows[j] ^= y
    return not any(rows)


def run():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    sums = Counter()
    cases = list(triples())
    assert len(cases) == 16 and sum(w for _, w in cases) == N**3
    assert 8*512 / (3*(1-Q(1, 512))) < Q(N, 120)
    assert Q(3, N) < eps**2
    for (a, b, c), w in cases:
        D, V, W = discrepancy(a, b), discrepancy(a, c), discrepancy(b, c)
        assert D ^ V ^ W ^ discrepancy(a ^ b, a ^ c) == 0
        X, Y = loss(a, b, c), loss(a, a ^ b, a ^ c)
        actual = estimate(a, c, a ^ c)
        wrong = estimate(a, c, c)
        assert actual == (e(a) if V else 0) and wrong == 0
        assert tensor_zero(D ^ actual, X, Y)
        left = len(echelon(X + [e(b)])) - bool(b)
        right = len(echelon(Y + [e(a ^ b)])) - bool(a ^ b)
        extra = ~(e(b) | e(a ^ b))
        err = ((D ^ actual) & extra).bit_count()
        assert err <= left + right
        sums["rho"] += w*D.bit_count()
        sums["left"] += w*left
        sums["right"] += w*right
        sums["actual"] += w*err
        sums["same"] += w*((D ^ wrong) & extra).bit_count()
        sums["not_contained"] += w*bool(reduce_mod(e(b), X))
        sums["recurring"] += w*(D & (V | W) & ~(e(a) | e(b))).bit_count()
        sums["popular"] += w*(e(a) & (e(b) | e(c) | W)).bit_count()
    means = {name: Q(n, N**3) for name, n in sums.items()}
    assert means["rho"] == rho
    assert means["left"] == means["right"] <= 5*eps*rho
    assert means["recurring"] <= 2*eps*rho and means["popular"] <= eps*rho
    assert means["actual"] == 2*T/N < 10*eps*rho < means["same"] == T
    assert means["not_contained"] > 0
    print(f"{len(cases)} orbits, {N**3} ordered triples including repetitions, N={N}")
    for name, val in means.items():
        print(f"{name}: {val}")
    print("actual / allowed:", means["actual"]/(10*eps*rho))
    print("same argument / allowed:", means["same"]/(10*eps*rho))


if __name__ == "__main__":
    run()
