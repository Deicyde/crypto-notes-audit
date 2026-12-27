"""Finite checks of a walk uniform on all odd permutations except one.

Enumerate n = 4, 5, 6 and powers r = 1,...,6. No size here meets the
paper's growth threshold. These tests check formulas on small instances.
They do not prove asymptotic bounds or refute any numbered theorem.
Run with python3 -B omitted.py, using the standard library only.
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import factorial, perm


def mul(g, h):
    """Apply h first, then g, as for multiplication of permutations in Lean."""
    return tuple(g[i] for i in h)


def sign(g):
    return (-1) ** sum(a > b for i, a in enumerate(g) for b in g[i + 1:])


def convolve(counts, steps):
    """Count ordered positive words by their products. Each step has weight one."""
    result = Counter()
    for g, weight in counts.items():
        for h in steps:
            result[mul(g, h)] += weight
    return result


def collisions(n, t, counts, total):
    """Sum squared image probabilities over all ordered distinct t-tuples."""
    squares = 0
    for x in permutations(range(n), t):
        images = Counter()
        for g, weight in counts.items():
            images[tuple(g[i] for i in x)] += weight
        squares += sum(c * c for c in images.values())
    return Fraction(squares, total * total)


def check(n):
    ident = tuple(range(n))
    group = list(permutations(ident))
    signs = {g: sign(g) for g in group}
    size = factorial(n)
    N = size // 2
    s = (1, 2, 3, 0) + ident[4:]
    q = tuple(s.index(i) for i in ident)
    steps = {g for g in group if signs[g] == -1 and g != q}
    assert len(steps) == N - 1 and s in steps and q not in steps
    assert mul(s, q) == mul(q, s) == ident and q != ident
    assert all(g in steps for g in group if sum(i != j for i, j in enumerate(g)) == 2)
    print(f"n={n}  n!={size}  N={N}  |S|={len(steps)}")
    counts = Counter({ident: 1})
    ball = {ident}
    special = ident
    for r in range(1, 7):
        counts = convolve(counts, steps)
        total = sum(counts.values())
        assert total == (N - 1) ** r
        special = mul(special, q)
        parity = (-1) ** r
        coset = {g for g in group if signs[g] == parity}
        assert set(counts) == (steps if r == 1 else coset)
        ball.update(counts)
        assert (q in ball) == (r >= 3)
        assert len(ball) == (N if r == 1 else size - 1 if r == 2 else size)

        bias = Fraction(sum(signs[g] * c for g, c in counts.items()), total)
        assert bias == parity
        scaled = {g: Fraction(size * counts[g], total) for g in group}
        for g in group:
            expected = 0
            if signs[g] == parity:
                expected = 2 + Fraction(2 * parity * (N * int(g == special) - 1), total)
            assert scaled[g] == expected
        signed = max(abs(scaled[g] - 1 - bias * signs[g]) for g in group)
        ordinary = max(abs(scaled[g] - 1) for g in group)
        assert signed == Fraction(2, (N - 1) ** (r - 1))
        assert ordinary == 1 + Fraction(2, (N - 1) ** (r if r % 2 else r - 1))

        scores = [collisions(n, t, counts, total) for t in range(n - 1)]
        for t, score in enumerate(scores):
            assert score == 1 + Fraction(perm(n, t) - 1, (N - 1) ** (2 * r))
            assert 1 <= score <= 2
        print(f"  r={r}  |S^r|={len(counts)}  |words of length <=r|={len(ball)}"
              f"  signed={signed}  ordinary={ordinary}")
        print(f"    a_t for t=0..{n-2}  " + "  ".join(map(str, scores)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks execute.")
    print("Exact counts. Deviations use n! times the point probability.")
    for degree in (4, 5, 6):
        check(degree)
    print("All checks passed. The omitted inverse takes three positive letters or one inverse letter.")
    print("These finite samples are below the paper's growth threshold.")
