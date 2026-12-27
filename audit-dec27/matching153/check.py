"""Exhaustive small hosts. These tests use no hardness assumptions."""
from itertools import permutations, product


def split(n, colors):
    d = len(colors)-1
    p = lambda u, i: u*(2*d+1)+i
    z = lambda u, j: p(u, d+1+j)
    edges = {(p(u, i), p(sigma[u], i)) for i, sigma in enumerate(colors) for u in range(n)}
    for u, j in product(range(n), range(d)):
        for i in (j, j+1):
            edges.update(((p(u, i), z(u, j)), (z(u, j), p(u, i))))
    assert len(edges) == (5*d+1)*n
    return n*(2*d+1), edges


def replacement(n, edge, r):
    """Return the variable edge and the edges fixed to one under projection."""
    l, extra = divmod(r, 2)
    u, v = edge
    assert l >= 2
    # Left endpoint, then right/left internal pairs, then right endpoint.
    vertices = [u] + [n+k//2 for k in range(2*l)] + [v]
    orient = lambda i, j: (vertices[i], vertices[j]) if i%2 == 0 else (vertices[j], vertices[i])
    fixed = {orient(i, i+1) for i in range(1, 2*l+1)}
    if extra:
        fixed.add(orient(1, 4))
    assert len(fixed) == r and orient(0, 1) not in fixed
    return n+l, orient(0, 1), fixed


def pm(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
    partner = [-1]*n

    def augment(u, seen):
        for v in adj[u]:
            if v in seen:
                continue
            seen.add(v)
            if partner[v] < 0 or augment(partner[v], seen):
                partner[v] = u
                return True
        return False

    return all(augment(u, set()) for u in range(n))


def differences(n, edges):
    graph = [[] for _ in range(2*n)]
    for u, v in edges:
        graph[u].append(n+v)
        graph[n+v].append(u)
    unseen = set(range(2*n))
    diff = []
    while unseen:
        todo, balance = [unseen.pop()], 0
        while todo:
            x = todo.pop()
            balance += 1 if x >= n else -1
            for y in graph[x]:
                if y in unseen:
                    todo.append(y)
                    unseen.remove(y)
        diff.append(balance)
    return sorted(diff)


def host(n, edges):
    for side in (0, 1):
        assert all(sum(e[side] == v for e in edges) <= 3 for v in range(n))
    for e in edges:
        assert pm(n, edges - {e})
        assert pm(n, {e} | {f for f in edges if f[0] != e[0] and f[1] != e[1]})


hosts = variants = projected = 0
for n, d in ((1, 2), (2, 1)):
    for colors in product(list(permutations(range(n))), repeat=d+1):
        m, edges = split(n, colors)
        host(m, edges)
        hosts += 1
        old = min(edges)
        for r in (5, 6):
            a, variable, fixed = replacement(m, old, r)
            graph = (edges - {old}) | {variable} | fixed
            assert len(graph) == len(edges) + r
            host(a, graph)
            assert len(differences(a, graph)) == len(differences(m, edges))
            variants += 1
            for values in product((False, True), repeat=len(edges)):
                X = {e for e, value in zip(sorted(edges), values) if value}
                Y = (X - {old}) | fixed | ({variable} if old in X else set())
                assert differences(m, X) == differences(a, Y)
                assert pm(m, X) == pm(a, Y)
                projected += 1
print(f"split hosts={hosts}, path replacements={variants}, projected subgraphs={projected}")
print("All hosts are subcubic. Every edge can be used and avoided in a perfect matching.")
print("Every projection preserves matching and the multiset of component imbalances.")
