"""Exact finite checks of the value-to-odd-cut argument. Python 3.10 or later."""
from itertools import combinations, product


def matchings(v):
    if not v:
        yield ()
        return
    for j in range(1, len(v)):
        for rest in matchings(v[1:j] + v[j+1:]):
            yield ((v[0], v[j]),) + rest


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def signed_test():
    # Every entry and objective below is measured in eighths. Error = 1/4.
    E = list(combinations(range(4), 2))
    points = [tuple(8*int(e in M) for e in E) for M in matchings(list(range(4)))]
    W = points[0]
    i, j = W.index(8), W.index(0)
    b = [1 if z else 2 for z in W]
    models = [tuple(z + (k == j) for k, z in enumerate(M)) for M in points]
    witness = tuple(z + 4*(k == i) - (k == j) for k, z in enumerate(W))
    models.append(witness)
    assert min(witness) == -1
    assert dot(b, witness) == min(dot(b, z) for z in models) == 18
    errors = set()
    for c in product(range(3), repeat=6):
        cost = min(dot(c, z) for z in models)
        errors.add(cost - min(dot(c, M) for M in points))
    assert min(errors) == -2 and max(errors) == 2
    scores = []
    for mask in product(range(2), repeat=6):
        c = tuple(z-t for z, t in zip(b, mask))
        assert dot(c, W) == min(dot(c, M) for M in points)
        scores.append(dot(mask, witness) - dot(mask, W))
    assert max(scores) == 4
    print("K4: all 729 prices within 1/4. Signed optimizer reaches positive excess 1/2.")


def binary_test(n):
    E = list(combinations(range(n), 2))
    points = [tuple(int(e in M) for e in E) for M in matchings(list(range(n)))]
    # Work in units of 1/(n-1). The barycenter has every coordinate 1.
    scale = n - 1
    model = [(1,)*len(E)]
    for M in points:
        for i, t in enumerate(M):
            if t:
                v = tuple(scale*(z + 10*(i == j)) for j, z in enumerate(M))
                assert sum(v) > scale*n//2
                model.append(v)
    for c in product(range(2), repeat=len(E)):
        assert min(dot(c, z) for z in model) == scale*min(dot(c, M) for M in points)
    print(f"K{n}: {2**len(E)} binary prices exact, no matching in the model.")


def copies(m, t, pad):
    # A cycle of even length. The argument needs no hardness of these examples.
    n = m*t + pad
    E = list(combinations(range(n), 2))
    graph = {(a, b) for a, b in combinations(range(m), 2) if b-a in (1, m-1)}
    copies = {(a+j*m, b+j*m) for a, b in graph for j in range(t)}
    padding = {(i, i+1) for i in range(m*t, n, 2)}
    F = set(E) - copies - padding
    costs = []
    for w in range(1, 2**m, 2):
        # Enumerate odd subsets by choosing the final bit to force odd parity.
        mask = (w & ~1) | (1 - ((w >> 1).bit_count() % 2))
        assert mask.bit_count() % 2 == 1
        def inside(i, j):
            return int(i//m == j and (mask >> (i % m)) & 1)
        cost = {}
        for a, b in E:
            hits = sum(inside(a, j) ^ inside(b, j) for j in range(t))
            cost[a,b] = 2 if (a,b) in F else int(hits > 0)
            assert cost[a,b] >= hits
        costs.append(cost)
    count = 0
    for M in matchings(list(range(n))):
        count += 1
        for price in costs:
            assert sum(price[e] for e in M) >= t
    print(f"{t} cycles of order {m}, {pad} padding vertices: {count} matchings x {len(costs)} odd sets.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    signed_test()
    binary_test(4)
    binary_test(6)
    copies(4, 2, 2)
    copies(4, 3, 0)
    copies(6, 2, 0)
