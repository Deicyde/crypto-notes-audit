"""Check the diagonal averaging step for all 278 binary events in dimensions 0 to 3."""
from collections import Counter
from itertools import product
from math import comb


def check(n):
    # Each bit has probability 1/4 of being one. The 4 labels are equiprobable.
    points = list(product(range(2), repeat=n))
    D = len(points)
    diagonals = {a: (a, tuple(1-i for i in a)) for a in points}
    draws = list(product(range(2), repeat=2*n))
    mass = {z: 3**(2*n - sum(z)) for z in draws}
    tables = {z: {a: points.index(tuple(z[2*i+a[i]] for i in range(n))) for a in points} for z in draws}
    for f in range(2**D):
        values = [(f >> j) & 1 for j in range(D)]
        K = 4**n
        b = sum(x*3**(n-sum(a)) for a, x in zip(points, values))
        empirical = 0
        counts = {a: Counter() for a in points}
        for z in draws:
            v = {a: values[tables[z][a]] for a in points}
            total = sum(v.values())
            both = {a: v[u]+v[w] for a, (u, w) in diagonals.items()}
            assert sum(both.values()) == 2*total
            empirical += mass[z]*total
            # Jensen for the exponential with base 2 and integer-scaled exponents.
            assert D*2**(2*total) <= sum(2**(D*i) for i in both.values())
            for a, i in both.items():
                counts[a][i] += mass[z]
        assert empirical == D*b*K
        for row in counts.values():
            assert all(row[i] == comb(2, i)*b**i*(K-b)**(2-i) for i in range(3))
    print(f"outside coordinates={n}, events={2**D}, grids per event={len(draws)}, diagonals per grid={D}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for dim in range(4):
        check(dim)
    print("All diagonal laws, average identities and finite convexity inequalities matched.")
