"""Check every positive-mass partial assignment in the six-position example."""

if not __debug__:
    raise RuntimeError("Run this check without Python optimization.")

from collections import Counter
from itertools import combinations, islice, product
from operator import itemgetter

r = 6
size = r ** 6
edges = tuple(combinations(range(4), 2))
low = range(1, r + 1)
high = range(r + 1, 2 * r)
weights = {}  # Doubled so that all arithmetic is integral.


def add(row, mass):
    assert row not in weights
    assert len(row) == 6 and all(0 <= x < 2 * r for x in row)
    weights[row] = mass


for pos in range(6):
    for word in product(low, repeat=5):
        if word != (1,) * 5:
            add(word[:pos] + (0,) + word[pos:], 2)
for word in islice(product(high, repeat=6), size - 6 * r**5 + 4):
    add(word, 2)
ordinary = list(weights)
special = [tuple(0 if i in edge else r + 1 for edge in edges) for i in range(4)]
for row in special:
    add(row, 1)

assert len(weights) == size + 2 and sum(weights.values()) == 2 * size
assert len(ordinary) == size - 2 and all(row.count(0) <= 1 for row in ordinary)
print("Distinct rows:", len(weights), "ordinary:", len(ordinary), "special:", len(special))
print("Total doubled weight:", sum(weights.values()))
# A pattern not in the counter has zero probability. All 64 choices of
# positions are checked, including the empty and full prescriptions.
patterns = 0
for j in range(7):
    peak = 0
    for positions in combinations(range(6), j):
        take = itemgetter(*positions) if j else lambda row: ()
        mass = Counter()
        for row, w in weights.items():
            mass[take(row)] += w
        patterns += len(mass)
        peak = max(peak, max(mass.values()))
    limit = 2 * r ** (6 - j)
    assert peak <= limit
    print(f"Specified positions {j}: maximum doubled weight {peak}, limit {limit}")
print("Positive-mass patterns:", patterns)

# Every passing uniform subset must have at least size rows. The six
# ordinary deletion pools are disjoint because each ordinary row has at
# most one zero. Derive a lower bound for each of the 16 choices of stars.
cap = len(weights) // r
base = [sum(x[j] == 0 for x in ordinary) for j in range(6)]
assert cap == r**5 and base == [cap - 1] * 6
for t in range(5):
    allowed = len(ordinary) + t - size
    for selected in combinations(special, t):
        needed = sum(max(0, base[j] + sum(x[j] == 0 for x in selected) - cap)
                     for j in range(6))
        assert needed == t * (t - 1) // 2
        assert needed > allowed
    print(f"Retained special rows {t}: deletion budget {allowed}, needed {needed}")
print("No nonempty uniform subset passes.")
