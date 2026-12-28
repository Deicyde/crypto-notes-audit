"""Reconstruct the candidate frame from a triple orbit, without naming advice."""
from collections import defaultdict, deque
from itertools import product
from math import factorial


def orbit(seed, edges):
    seen = {seed}
    queue = deque([seed])
    while queue:
        for v in edges(queue.popleft()):
            if v not in seen:
                seen.add(v)
                queue.append(v)
    return seen


def test(r):
    words = list(product(range(8), repeat=r))
    n = len(words)
    D = max(d for d in range(2, n + 1) if n ** (d.bit_length() - 1) <= n ** 3)
    assert D == min(n, 15)

    # Each generator acts identically on all three words in the triple.
    def moves(triple):
        for i in range(r):
            for j in range(7):
                yield tuple(x[:i] + (j + (x[i] == j) if x[i] in (j, j + 1) else x[i],)
                            + x[i+1:] for x in triple)
        for i in range(r - 1):
            yield tuple(x[:i] + (x[i+1], x[i]) + x[i+2:] for x in triple)

    forks = orbit(tuple((j,) + (0,) * (r - 1) for j in range(3)), moves)
    assert len(forks) == n * r * 7 * 6
    other, pred = defaultdict(set), defaultdict(set)
    for x, y, z in forks:
        other[x, y].add(z)
        pred[y].add(x)

    # Directed balls grow from the second endpoint back to the first.
    dist = {}
    for v in words:
        row = dist[v] = {v: 0}
        queue = deque([v])
        while queue:
            x = queue.popleft()
            for y in pred[x]:
                if y not in row:
                    row[y] = row[x] + 1
                    queue.append(y)
        assert len(row) == n and max(row.values()) < n * D + 1

    stars = {}
    for (x, y), zs in other.items():
        stars[x, y] = frozenset(v for v, row in dist.items() if row[x] < row[y]
                                 or any(row[x] < row[z] for z in zs))
    parts = defaultdict(set)
    for (x, y), star in stars.items():
        parts[star].update((star, stars[y, x]))
    frame = set(map(frozenset, parts.values()))
    expected = {frozenset(frozenset(x for x in words if x[i] == a)
                          for a in range(8)) for i in range(r)}
    assert frame == expected
    assert len({tuple(x in star for star in parts) for x in words}) == n
    print(f"r={r} n={n} D={D} forks={len(forks)} stars={len(parts)} parts={len(frame)}")


if __name__ == "__main__":
    for r in [1, 2, 3]:
        test(r)
    assert factorial(15) == 1307674368000 < 2**41
    for c in [2, 31, 100, 1340]:
        r = 2 ** (24*c + 247)
        assert (r//2).bit_length() - 1 == 2 * (123 + 12*c)
    print("15! < 2^41 and sample exponent identities checked")
