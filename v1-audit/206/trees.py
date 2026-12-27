"""Exact finite test of the hidden-coordinate obstruction. Standard library only."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import lcm, prod


def optimum(nodes, t, budgets):
    # Interpolate at zero using these clean, nonzero evaluation points.
    a = [prod(Q(-v, u-v) for v in nodes if u != v) for u in nodes]
    k = len(a)
    assert all(a)
    for j in range(k):
        assert sum(c*u**j for c, u in zip(a, nodes)) == int(j == 0)
    unit = lcm(*(v.denominator for v in a))
    weights = tuple(int(c*unit) for c in a)

    @cache
    def stop(remaining):
        # Count the inputs for each possible answer, in integer units.
        counts = {0: 1}
        for w in remaining:
            nxt = Counter()
            for old, number in counts.items():
                for digit in range(t):
                    nxt[old + w*digit] += number
            counts = nxt
        return max(counts.values())

    @cache
    def best(remaining, q):
        # Past replies translate the target by a known constant. The t
        # children can optimize independently, each with the same best count.
        value = stop(remaining)
        if q:
            for i in range(len(remaining)):
                tail = remaining[:i] + remaining[i+1:]
                value = max(value, t * best(tail, q-1))
        return value

    scores = [Q(best(weights, q), t**k) for q in budgets]
    for q, score in zip(budgets, scores):
        if q < k:
            assert score <= Q(1, t)
        if q == k-1:
            assert score == Q(1, t)
        if q == k:
            assert score == 1
    return scores


for k, t, budgets in ((4, 3, (1, 2, 3, 4)), (16, 2, (2,))):
    masks = list(combinations(range(1, 2*k+1), k)) if k == 4 else [tuple(range(1, k+1))]
    data = [optimum(s, t, budgets) for s in masks]
    print(f"k={k}, n={2*k}, t={t}, clean sets={len(masks)}, inputs per set={t**k}")
    for q, row in zip(budgets, zip(*data)):
        print(f"  q={q}: optimal average success ranges from {min(row)} to {max(row)}")
