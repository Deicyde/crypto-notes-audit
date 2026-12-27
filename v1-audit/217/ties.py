"""Exhaustive integer check of the tie example in README.md. No dependencies."""

from collections import Counter
from itertools import combinations, product
from math import prod


def values(vertex):
    x, y, z = vertex
    result = []
    for _ in range(4):
        result.append(x - 2 * y)
        x, y = 1 - y, x
    return result + [2 * z - 1]


vertices = list(product(range(2), repeat=3))
edges = [(u, v) for u, v in combinations(vertices, 2)
         if sum(a != b for a, b in zip(u, v)) == 1]
table = {v: values(v) for v in vertices}
planes = range(5)


def cuts(forms):
    return {(u, v, g) for u, v in edges for g in planes
            if forms[u][g] * forms[v][g] < 0}


original = cuts(table)
hits = Counter((u, v) for u, v, _ in original)
per_plane = [sum(g == k for _, _, g in original) for k in planes]
assert len(edges) == 12 and all(hits[e] == 1 for e in edges)
assert per_plane == [2, 2, 2, 2, 4]
assert all(row.count(0) == 1 and prod(row) == 0 for row in table.values())
print("Original: 12 edges, each cut once. Essential cuts per plane:", per_plane)
print("Zero factors at each vertex: 1. Product identically zero on the cube.")

# Independent choices include all sufficiently small geometric perturbations
# that miss the vertices. Some sign patterns need not be geometrically realizable.
ties = [(v, g) for v in vertices for g in planes if table[v][g] == 0]
extra = Counter()
for choices in product((-1, 1), repeat=len(ties)):
    changed = {v: row.copy() for v, row in table.items()}
    for (v, g), sign in zip(ties, choices):
        changed[v][g] = sign
    new = cuts(changed)
    assert original <= new
    extra[len(new - original)] += 1
assert extra == {8: 16, 9: 64, 10: 96, 11: 64, 12: 16}
print("Additional plane-edge incidences -> number of tie resolutions:", dict(extra))

# Omit precisely the factors vanishing at a minimum-zero vertex.
pivot = min(vertices, key=lambda v: table[v].count(0))
keep = [g for g in planes if table[pivot][g] != 0]
q = {v: prod(table[v][g] for g in keep) for v in vertices}
assert q[pivot] != 0 and all(q[u] * q[v] <= 0 for u, v in hits)
mass = sum(a * a for a in q.values())
weighted = sum(q[u] ** 2 + q[v] ** 2 for u, v in hits)
energy = sum((q[u] - q[v]) ** 2 for u, v in edges)
upper = 2 * len(keep) * mass
assert 0 < mass and weighted == 3 * mass and weighted <= energy <= upper
print(f"Reduced product: mass {mass}. Weighted count {weighted} <= energy {energy} <= {upper}.")
