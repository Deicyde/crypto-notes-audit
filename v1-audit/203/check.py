"""Finite checks for Note 203. Python 3, standard library, run with assertions enabled."""
from collections import defaultdict
from fractions import Fraction
from itertools import product


def times(x, y, mask):
    """Carryless multiplication in F_2[z], truncated after degree m."""
    result = 0
    while y:
        if y & 1:
            result ^= x
        x <<= 1
        y >>= 1
    return result & mask


def closure(m):
    mask = (1 << (m + 1)) - 1
    z = 2 & mask
    identity = (1, 0, 0, 1, 0)
    # In F_2, -theta^2 = theta. The fifth entry packs both additive counters.
    steps = [(1 ^ (z * t), z, z * t, 1 ^ (z * t), 1 << i)
             for i, t in enumerate((0, 1))]

    def mul(x, y):
        a, b, c, d, e = x
        p, q, r, s, t = y
        return (times(a, p, mask) ^ times(b, r, mask),
                times(a, q, mask) ^ times(b, s, mask),
                times(c, p, mask) ^ times(d, r, mask),
                times(c, q, mask) ^ times(d, s, mask), e ^ t)

    pending = [identity]
    seen = {identity}
    graph = defaultdict(set)
    while pending:
        x = pending.pop()
        for i, step in enumerate(steps):
            y = mul(x, step)
            assert x != y and mul(y, step) == x
            assert x[4] ^ y[4] == 1 << i
            if y not in seen:
                seen.add(y)
                pending.append(y)
            vertex = (i, frozenset([x, y]))
            graph[x].add(vertex)
            graph[vertex].add(x)

    # Walk the actual incidence graph and verify one simple cycle covers it.
    assert all(len(row) == 2 for row in graph.values())
    walk = set()
    prev, cur = None, identity
    while cur not in walk:
        walk.add(cur)
        prev, cur = cur, next(v for v in graph[cur] if v != prev)
    M = len(seen)
    assert cur == identity and len(walk) == len(graph) == 2 * M
    assert len(walk) > 2 * m and 1 <= M <= 2 ** (3 * m + 2)
    # Check each degree pair independently by merging positions forced equal.
    for d in product([0, 1], repeat=2):
        unseen = set(seen)
        dim = 0
        while unseen:
            pending = [unseen.pop()]
            dim += 1
            while pending:
                x = pending.pop()
                for i in range(2):
                    if d[i] == 0:
                        y = mul(x, steps[i])
                        if y in unseen:
                            unseen.remove(y)
                            pending.append(y)
        assert dim == [1, M // 2, M][sum(d)]
        assert 4 * dim <= M * (1 + d[0]) * (1 + d[1])
    return M, len(walk)


def incidence_test():
    # The two parts have the same lists of ranges, distinguished by the part tag.
    B = set(range(8))
    X = set(range(8, 17))
    rows = [B | {8}] + [(X - {8 + (j + 1) % 9}) | {j % 8} for j in range(9)]
    owner = [0] * 8 + list(range(1, 10))
    lines = [[x] + sorted(rows[r] - {x}) for x, r in enumerate(owner)]
    assert len({frozenset(row) for row in rows}) == 10
    assert all(len(row) == len(set(row)) == 9 and row[0] == x for x, row in enumerate(lines))
    for x in range(17):
        reached = {x}
        for _ in range(17):
            reached.update(set().union(*(set(lines[y]) for y in list(reached))))
        assert reached == B | X

    # For either predicate, unpaired vertices increase |S| without adding edges.
    memberships = [{j for j, row in enumerate(rows) if x in row} for x in range(17)]
    maxima = [Fraction(-9)] * 2
    for mask in range(1, 1 << len(rows)):
        chosen = {i for i in range(10) if (mask >> i) & 1}
        counts = [sum(r in chosen for r in owner), sum(rr <= chosen for rr in memberships)]
        if mask == 1:
            assert counts == [8, 0]
        for i, count in enumerate(counts):
            excess = Fraction(count, len(chosen)) - Fraction(9 * len(chosen), 10)
            maxima[i] = max(maxima[i], excess)
    assert maxima[0] > 6 >= maxima[1]
    print("q=9, connected anchored lines, 1023 paired subsets")
    print("Maximum excess with designated vertices / all memberships:", *maxima)


if __name__ == "__main__":
    assert __debug__
    incidence_test()
    cases = sorted(set(range(34)) | {2**k + j for k in range(5, 11) for j in (-1, 0, 1)})
    print("F_2, directions (0,1), both counters, all four degree pairs")
    print("m edges incidence_girth")
    for m in cases:
        M, girth = closure(m)
        assert M == 2 * max(2, 1 << m.bit_length())
        print(m, M, girth)
    print("Passed", len(cases), "truncation levels")
