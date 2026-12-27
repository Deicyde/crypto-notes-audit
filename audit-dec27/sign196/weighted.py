"""Exact integer check of the two-step cancellation and the tuple cutoff."""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import factorial

from omitted import collisions, mul, sign


def check(n):
    identity = tuple(range(n))
    group = list(permutations(identity))
    parity = {g: sign(g) for g in group}
    N = factorial(n) // 2
    table = {g: 1 + int(g[2] == 0) - int(g[2] == 1) for g in group if parity[g] < 0}
    steps = {g: v for g, v in table.items() if v}
    assert sum(steps.values()) == N and len(steps) == N - N // n
    assert sum(v * v for v in steps.values()) == N + 2 * N // n
    q = (2, 3, 1, 0) + identity[4:]
    inv = tuple(q.index(i) for i in identity)
    assert q not in steps and inv in steps and mul(q, inv) == identity
    print(f"n={n}, odd permutations={N}, positive weights={len(steps)}")
    scores = [collisions(n, t, steps, N) for t in range(n + 1)]
    expected = [1 + Fraction(2*t, n*(n-1)) for t in range(n - 2)]
    expected += [1 + Fraction(2, n)] + [2 + Fraction(4, n)] * 2
    assert scores == expected
    print("  first-step collision scores, t=0..n:", *scores)
    counts = Counter({identity: 1})
    ball = {identity}
    for r in range(1, 6):
        updated = Counter()
        for g, v in counts.items():
            for h, w in steps.items():
                updated[mul(g, h)] += v*w
        counts = updated
        ball.update(counts)
        assert sum(counts.values()) == N**r
        if r >= 2:
            assert all(counts[g] == int(parity[g] == (-1)**r)*N**(r-1) for g in group)
        assert (q in ball) == (r >= 3)
        assert (len(ball) == 2*N) == (r >= 3)
        print(f"  r={r}, exact support={len(counts)}, reached by r={len(ball)}, weight at q={counts[q]}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks execute.")
    for size in (5, 6):
        check(size)
    print("All checks passed. These small degrees are below the logarithmic threshold.")
