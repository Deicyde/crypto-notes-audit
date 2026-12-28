"""Construct the compact simple wheels and certify cuts by integer flows."""
from itertools import combinations, combinations_with_replacement, product
from collections import deque
from math import comb


def wheel(k, i):
    n, q, d, stars = 4*k, k-1-i, 2*k+i, 2+i
    size, copies = n+i, n+1
    assert q >= stars
    triangles = [(a % stars, stars+2*a, stars+2*a+1) for a in range(q)]
    ports = range(n-d, n)
    assert stars+2*q == ports.start
    expand = set(range(stars)) | {x for _, x, _ in triangles}
    assert len(expand) == k+1
    blocks = []
    width = 1   # rim vertex in each sector
    for x in range(n):
        blocks.append(range(width, width+(size if x in expand else 1)))
        width += len(blocks[-1])
    assert width == n+1+(k+1)*(size-1)
    count = 1+copies*width
    edges = set()

    def add(u, v):
        assert 0 <= u < count and 0 <= v < count and u != v
        edge = min(u, v), max(u, v)
        assert edge not in edges
        edges.add(edge)

    def lamp(x, slot):
        return start+blocks[x][slot if x in expand else 0]

    for sector in range(copies):
        start = 1+sector*width
        add(0, start)
        for x in ports:
            add(start, lamp(x, 0))
            add(lamp(x, 0), 1+(sector+1) % copies*width)
        for x, y in combinations(range(n), 2):
            add(lamp(x, y-1), lamp(y, x))
        for tri in triangles:
            for x, y in zip(tri, tri[1:]+tri[:1]):
                add(lamp(x, n-1), lamp(y, n-1+i))
        for x in expand:
            for a, b in combinations(blocks[x], 2):
                add(start+a, start+b)
    old = copies*(1+comb(n, 2)+3*q+2*d)
    assert len(edges) == old+copies*(k+1)*comb(size, 2)
    shift = lambda x: 0 if x == 0 else 1+(x-1+width) % (count-1)
    assert all(tuple(sorted((shift(u), shift(v)))) in edges for u, v in edges)
    # Explicit cuts of size size. Isolate the first inner gadget, or the hub.
    side = set(range(2, 1+width)) if not i else {0}
    assert sum((x in side) != (y in side) for x, y in edges) == size
    graph = [[] for _ in range(count)]
    for j, (a, b) in enumerate(sorted(edges)):
        graph[a].append((b, 2*j))
        graph[b].append((a, 2*j+1))
    for source in range(1, width+1):
        certify(graph, len(edges), source, size)
    print('k', k, 'i', i, 'vertices', count, 'edges', len(edges),
          'root flows', width, 'exact connectivity', size,
          'all-clique order', (1+copies*(n+1))*(old+size+1))


def certify(graph, edge_count, source, target):
    # One signed unit of capacity per undirected edge. Its residuals sum to two.
    residual = bytearray([1])*(2*edge_count)
    for _ in range(target):
        parent = [None]*len(graph)
        parent[source] = (-1, -1)
        todo = deque([source])
        while todo and parent[0] is None:
            u = todo.popleft()
            for v, e in graph[u]:
                if parent[v] is None and residual[e]:
                    parent[v] = (u, e)
                    if v == 0:
                        break
                    todo.append(v)
        assert parent[0] is not None
        v = 0
        while v != source:
            v, e = parent[v]
            residual[e] -= 1
            residual[e ^ 1] += 1
    assert all(residual[j]+residual[j+1] == 2 for j in range(0, 2*edge_count, 2))
    for x, adj in enumerate(graph):
        net = sum(1-residual[e] for _, e in adj)
        assert net == target*((x == source)-(x == 0))


def feasible(scores):
    # Exact subset test. The lowest t scores minimize the sum at each size t.
    running = 0
    for j, score in enumerate(sorted(scores), 1):
        running += score
        if running < comb(j, 2):
            return False
    return running == comb(len(scores), 2)


def extend(a, m):
    total = comb(len(a), 2)
    deficit = total-sum(a)
    assert deficit >= 0 and deficit % m == 0
    b = list(a)
    for _ in range(deficit//m):
        j = b.index(min(b))
        b[j] += m
    assert max(b)-min(b) <= m and feasible(b)
    return b


def all_residues(m):
    n, num = 2*m-1, 0
    for a in combinations_with_replacement(range(m), n):
        if (sum(a)-comb(n, 2)) % m == 0:
            extend(a, m)
            num += 1
    k = (m-1)//2
    assert not feasible([k-1]*(2*k)+[3*k]*(2*k))
    print('modulus', m, 'sorted compatible prescriptions at', n, 'vertices', num)


def wheel_lifts():
    total = 0
    for i in (0, 1):
        for k in range(3+2*i, 16):
            m, n = 2*k+1, 4*k+i
            # All ordinary slots get one edge. Among the rest distribute the
            # extra incidences from j triangles as 2j, or as j and j.
            for j in range(1, k-1-i+1):
                others = [2*j] if not i else [j, j]
                for p in range(4*k):
                    for e in product(*(range(-d, d+1, 2) for d in others)):
                        extra = [1]*p+[-1]*(4*k-1-p)+list(e)
                        if sum(extra) % m:
                            continue
                        if not i:
                            scores = [2*k-1]*p+[2*k]*(4*k-1-p)+[p]
                        else:
                            scores = extend([((n-1-x)*(k+1)) % m for x in extra], m)
                        assert feasible(scores)
                        assert all((2*s-(n-1)+x) % m == 0 for s, x in zip(scores, extra))
                        total += 1
    print('compatible slot patterns through k=15, including larger stars', total)


def double_edge():
    # The construction in Cliques.lean uses two K5 blocks at l = 2.
    arcs = list(combinations(range(5), 2))
    lifts = old = 0
    for a, b in product((-1, 1), repeat=2):
        if (a+b) % 7:
            continue
        old += 1
        for signs in product((-1, 1), repeat=len(arcs)):
            net = [a, b, 0, 0, 0]
            for (x, y), sign in zip(arcs, signs):
                net[x] += sign
                net[y] -= sign
            lifts += all(x % 7 == 0 for x in net)
    assert old == 2 and lifts == 0
    print('doubled edge modulus 7, old orientations', old, 'local lifts', lifts)


double_edge()
for m in [3, 5, 7, 9]:
    all_residues(m)
wheel_lifts()
for k, i in [(3, 0), (5, 1)]:
    wheel(k, i)
