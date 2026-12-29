"""Check both orders of the inverse calculation on all small permutations."""

from itertools import permutations

if not __debug__:
    raise RuntimeError("Run without -O")
for m in range(4):
    n = 2**m
    points = tuple(range(n))
    count = 0
    for pi in permutations(points):
        inv = [pi.index(y) for y in points]
        for y in range(n - 1):
            swap = list(points)
            swap[y], swap[y + 1] = y + 1, y
            for c in (False, True):
                g = swap if c else points
                forward = [g[z] for z in pi]
                back = [inv[z] for z in g]
                assert all(back[forward[x]] == forward[back[x]] == x for x in points)
                count += 1
    print("width", m, "permutation, adjacent pair and flag cases", count)
