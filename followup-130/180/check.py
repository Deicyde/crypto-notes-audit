"""Enumerate connected gluings of two or four oriented triangles."""
from collections import Counter


def pairings(positions, rev):
    if not positions:
        yield tuple(rev)
        return
    i = positions[0]
    for j in positions[1:]:
        rev[i], rev[j] = j, i
        yield from pairings([k for k in positions[1:] if k != j], rev)


for size in (6, 12):
    step = [3*(i//3)+(i+1)%3 for i in range(size)]
    counts = Counter()
    for rev in pairings(list(range(size)), [None]*size):
        reached = {0}
        todo = [0]
        while todo:
            i = todo.pop()
            for j in (step[i], rev[i]):
                if j not in reached:
                    reached.add(j)
                    todo.append(j)
        if len(reached) != size:
            continue
        seen = set()
        vertices = 0
        for i in range(size):
            if i in seen:
                continue
            vertices += 1
            while i not in seen:
                seen.add(i)
                i = step[rev[i]]
        genus = max(0, 2 + size//6 - vertices)//2
        assert size + 12 == 6*(2*genus+vertices)
        counts[genus, vertices] += 1
    print(f"{size//3} faces, connected gluings by (genus, vertices) = {sorted(counts.items())}")
