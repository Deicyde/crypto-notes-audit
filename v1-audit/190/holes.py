"""Check the least saturated relation on the literal suffixes, for small graphs."""
from collections import Counter
from itertools import combinations, permutations

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def cycles(n, edge):
    for k in range(4, n+1):
        for subset in combinations(range(n), k):
            pairs = sum(edge[i, j] for i, j in combinations(subset, 2))
            for order in permutations(subset[1:]):
                if order[0] > order[-1]:
                    continue
                a = subset[:1] + order
                included = sum(edge[a[i-1], a[i]] for i in range(k))
                yield a, included, pairs


def certify(a, n, edge, graph):
    k = len(a)
    word = []
    for i in range(k):
        assert graph & edge[a[i-1], a[i]]
        word.extend([(a[i], -1), (a[i-1], 1)])
    # Swap the commuting letters in each pair, freely cancel, and reduce.
    stack = []
    for i in range(0, 2*k, 2):
        for x, s in reversed(word[i:i+2]):
            if stack and stack[-1] == (x, -s):
                stack.pop()
            else:
                stack.append((x, s))
    assert not stack

    # A label from i to j must be the vector difference of their prefix counts.
    # Thus there are no missing labels when computing just an endpoint closure.
    prefix = [(0,)*n]
    for x, s in word:
        u = list(prefix[-1])
        u[x] += s
        prefix.append(tuple(u))
    def support(i, j):
        return {v for v in range(n) if prefix[i][v] != prefix[j][v]}
    points = range(len(prefix))
    forced = [{j for j in points if abs(i-j) <= 1} for i in points]
    while True:
        before = sum(map(len, forced))
        for j in points:
            for i, h in combinations(sorted(forced[j]), 2):
                if h in forced[i]:
                    continue
                union = support(i, j) | support(j, h)
                if all(graph & edge[v, w] for v, w in combinations(union, 2)):
                    forced[i].add(h)
                    forced[h].add(i)
        if before == sum(map(len, forced)):
            break
    assert len(word) not in forced[0]
    expected = {(i,j) for b in range(0, len(word), 2)
                for i in range(b, b+3) for j in range(b, b+3)}
    assert {(i, j) for i in points for j in forced[i]} == expected


for n in range(7):
    pairs = list(combinations(range(n), 2))
    edge = {p: 1 << i for i, e in enumerate(pairs) for p in (e, e[::-1])}
    search = list(cycles(n, edge))
    counts = Counter()
    for graph in range(1 << len(pairs)):
        for a, included, mask in search:
            if graph & mask == included:
                certify(a, n, edge, graph)
                counts[len(a)] += 1
                break
        else:
            counts[0] += 1
    print("vertices", n, "graphs", sum(counts.values()), "chordal", counts.pop(0),
          "checked by shortest induced cycle", sorted(counts.items()))
