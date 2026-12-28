"""Two ways of checking the terminal-current calculation, using integers alone."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb


@lru_cache(None)
def tournaments(scores):
    # Count labeled tournaments with this prescribed outdegree at every vertex.
    # Relabeling preserves the count, so we memoize the sorted tuple.
    n = len(scores)
    if n == 0:
        return 1
    if scores[0] < 0 or scores[-1] >= n or sum(scores) != comb(n, 2):
        return 0
    if any(sum(scores[:i]) < comb(i, 2) for i in range(2, n)):
        return 0
    groups = list(Counter(scores[1:]).items())

    def remove(j, wins, left):
        if j == len(groups):
            return tournaments(tuple(sorted(left))) if wins == 0 else 0
        s, size = groups[j]
        total = 0
        # The removed vertex beats t of the vertices in this degree class.
        for t in range(min(size, wins)+1):
            total += comb(size, t) * remove(j+1, wins-t,
                                          left + [s]*t + [s-1]*(size-t))
        return total

    return remove(0, scores[0], [])


def count_disjoint(k, i):
    m, q, d = 2*k+1, k-1-i, 2*k+i
    assert 3*q+d == 4*k
    # Group all assignments of orientations outside the complete graph by
    # backward leg counts a,b and counts of +2 and -2 interior imbalances.
    counts = Counter({(0, 0, 0, 0): 1})
    for j in range(d+q):
        if j < d:
            choices = [(x, y, int(x > y), int(x < y)) for x, y in product(range(2), repeat=2)]
        else:
            choices = [(0, 0, 0, 0)]*2 + [(0, 0, 1, 1)]*6
        updated = Counter()
        for key, mult in counts.items():
            for c in choices:
                updated[tuple(x+y for x, y in zip(key, c))] += mult
        counts = updated
    assert sum(counts.values()) == 4**d * 8**q
    found = Counter()
    for (a, b, pos, neg), mult in counts.items():
        if (a-b) % m:
            continue
        npos = 2*k+(a-b)//m
        sizes = (neg, 4*k-pos-neg, pos)
        for hi in product(*(range(s+1) for s in sizes)):
            if sum(hi) != npos:
                continue
            seq, ways = [], mult
            for z, c, t in zip((-1, 0, 1), sizes, hi):
                ways *= comb(c, t)
                seq += [3*k-z]*t + [k-1-z]*(c-t)
            found[a, b] += ways*tournaments(tuple(sorted(seq)))
    found = +found
    print('k', k, 'i', i, 'external choices', 4**d*8**q)
    for (a, b), n in sorted(found.items()):
        assert n == found[d-a, d-b] == found[b, a]
        print('  backwards', a, b, 'entry residue', (d-2*a) % m, 'orientations', n)
    r = k-q
    expected = {(a, a) for a in range(r, d-r+1)}
    if d == m:
        expected |= {(0, d), (d, 0)}
    assert set(found) == expected
    return sum(found.values())


def direct_check():
    # Verify the memoized labeled tournament counts independently.
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        counts = Counter()
        for word in product((0, 1), repeat=len(pairs)):
            scores = [0]*n
            for edge, i in zip(pairs, word):
                scores[edge[i]] += 1
            counts[tuple(scores)] += 1
        for scores, number in counts.items():
            assert tournaments(tuple(sorted(scores))) == number
    print('labeled tournaments through six vertices checked directly')


def orient(side, boosts):
    k = len(side)//2
    assert len(side) == 2*k and sum(boosts.values()) == k
    target = {x: k-boosts[x] for x in side}
    edges = set(combinations(sorted(side), 2))
    while True:
        deg = Counter(x for x, y in edges)
        starts = [x for x in side if deg[x] > target[x]]
        if not starts:
            assert all(deg[x] == target[x] for x in side)
            return edges
        parent, queue = {starts[0]: None}, [starts[0]]
        for x in queue:
            if deg[x] < target[x]:
                break
            for y in sorted(side):
                if y not in parent and (x, y) in edges:
                    parent[y] = x
                    queue.append(y)
        else:
            raise AssertionError('no path to a deficit')
        while parent[x] is not None:
            y = parent[x]
            edges.remove((y, x))
            edges.add((x, y))
            x = y


def check_layout(k, i, blocks=0, repeat=1):
    n, m, q, d = 4*k, 2*k+1, k-1-i, 2*k+i
    verts, ports = set(range(n)), set(range(n-d, n))
    fano = [tuple((j+z) % 7 for z in (0, 1, 3)) for j in range(7)]
    assert max(sum(len({col[x] for x in t}) == 2 for t in fano)
               for col in product(range(2), repeat=7)) == 6
    triangles, red = [], set()
    for j in range(blocks):
        triangles.extend(tuple(7*j+x for x in t) for t in fano)
        red.update(7*j+x for x in fano[0])
    first = 7*blocks
    for j in range(q-len(triangles)):
        start = first + 3*max(0, j-repeat+1)
        triangles.append((start, start+1, start+2))
        red.add(start)
    assert set().union(ports, *triangles) == verts and len(triangles) == q
    pos, neg, tri_edges = Counter(), Counter(), []
    for tri in triangles:
        left, right = set(tri) & red, set(tri)-red
        if not left or not right:
            x, y, z = tri
            tri_edges.extend(((x, y), (y, z), (z, x)))
        else:
            x, z = min(left), min(right)
            y, = set(tri)-{x, z}
            pos[x] += 1
            neg[z] += 1
            tri_edges.extend(((x, y), (y, z), (x, z)))
    beta = sum(pos.values())
    assert beta == q-blocks
    r = k-beta
    free = sorted(ports-set(pos)-set(neg))
    p, h = set(free[:r]), set(free[r:2*r])
    assert len(p) == len(h) == r
    pos.update(p)
    neg.update(h)
    plus = set(pos) | set(sorted(verts-set(pos)-set(neg))[:2*k-len(pos)])
    minus = verts-plus
    assert len(plus) == len(minus) == 2*k
    core = list(product(plus, minus)) + list(orient(plus, pos))
    core.extend((y, x) for x, y in orient(minus, neg))

    def regular(group):
        a = sorted(group)
        return [(x, a[(j+t) % len(a)]) for j, x in enumerate(a)
                for t in range(1, len(a)//2+1)]

    def verify(edges, left, right):
        assert Counter(tuple(sorted(e)) for e in edges) == Counter(combinations(range(n), 2))
        oriented = edges + tri_edges
        oriented.extend((x, -1) if x in left else (-1, x) for x in ports)
        oriented.extend((-2, x) if x in right else (x, -2) for x in ports)
        boundary = Counter(x for x, _ in oriented)
        boundary.subtract(y for _, y in oriented)
        assert all(abs(boundary[x]) == m for x in verts)
        assert boundary[-1] == d-2*len(left) and boundary[-2] == 2*len(right)-d
        return boundary[-1] % m

    residues = set()
    for a in range(r, d-r+1):
        backwards = set(sorted(ports-p-h)[:a-r])
        residues.add(verify(core, p | backwards, h | backwards))
    if d == m:
        tri_edges = [(t[j], t[(j+1) % 3]) for t in triangles for j in range(3)]
        cross = list(product(verts-ports, ports)) + regular(ports) + regular(verts-ports)
        residues.add(verify(cross, set(), ports))
        residues.add(verify([(y, x) for x, y in cross], ports, set()))
    blocked = set(range(m))-residues
    assert blocked == {(s*(2*j+1+i)) % m for s in (-1, 1) for j in range(1+blocks)}
    print('witnesses k', k, 'i', i, 'Fano blocks', blocks, 'repeat', repeat,
          'max boost', max(max(pos.values()), max(neg.values())), 'blocked', sorted(blocked))


if __name__ == '__main__':
    direct_check()
    for k, i in [(3, 0), (5, 1)]:
        print('  total', count_disjoint(k, i))
    for i in (0, 1):
        for k in (3+2*i, 4+2*i, 9, 16):
            check_layout(k, i)
        check_layout(24+2*i, i, repeat=8)
        for blocks in (1, 2):
            check_layout(14*blocks+3+2*i, i, blocks=blocks)
