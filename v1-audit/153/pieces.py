"""Check Note 153's actual compatibility predicate and a weaker alternative."""
from itertools import combinations, permutations, product
from math import prod


def choices(rows, assignment, k):
    out = []
    for i in range(k):
        left = [u for u in range(len(rows)) if assignment[u] == i]
        for right in product(*(rows[u] for u in left)):
            mask = sum(1 << v for v in set(right))
            out.append((i, mask, len(set(right)) == len(right)))
    return out


def clique_count(adjacency, k):
    # Unordered cliques by increasing vertex number. Spare vertices stay isolated.
    def count(pool, todo):
        if todo == 1:
            return pool.bit_count()
        total = 0
        while pool.bit_count() >= todo:
            low = pool & -pool
            pool ^= low
            total += count(pool & adjacency[low.bit_length()-1], todo-1)
        return total
    return count((1 << len(adjacency))-1, k)


def test(rows, assignment, k):
    vertices = choices(rows, assignment, k)
    adj = [0] * max(2*k, len(vertices)+1)
    weak = adj.copy()
    for a, b in combinations(range(len(vertices)), 2):
        i, p, ok = vertices[a]
        j, q, valid = vertices[b]
        if i != j and not p & q:
            weak[a] |= 1 << b
            weak[b] |= 1 << a
            if ok and valid:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
    # Omitted vertices of the host with missing chosen edges are isolated.
    return len(vertices), clique_count(adj, k), clique_count(weak, k)


def small():
    checks = weak_false = extra = empty = 0
    for n in range(4):
        for bits in range(1 << (n*n)):
            rows = [tuple(v for v in range(n) if bits >> (u*n+v) & 1) for u in range(n)]
            pm = sum(all(p[u] in row for u, row in enumerate(rows)) for p in permutations(range(n)))
            for k in (2, 3, 4):
                for coloring in product(range(k), repeat=n):
                    count, true, weak = test(rows, coloring, k)
                    assert true == pm and weak >= pm
                    assert count == sum(prod(len(row) for u, row in enumerate(rows)
                                             if coloring[u] == i) for i in range(k))
                    checks += 1
                    empty += len(set(coloring)) < k
                    weak_false += not pm and weak > 0
                    extra += weak > pm
    print('exhaustive checks', checks, 'with empty parts', empty,
          'cross-only false positives', weak_false, 'cross-only overcounts', extra)


def maximum(rows):
    owner = {}
    def visit(u, seen):
        for w in rows[u]:
            if w not in seen:
                seen.add(w)
                if w not in owner or visit(owner[w], seen):
                    owner[w] = u
                    return True
        return False
    return sum(visit(u, set()) for u in range(len(rows)))


def split(q, types, d):
    # A concrete model of the splitting step. Each color uses a permutation
    # of the old vertices. All point kinds stay in a single part.
    m = types*q*q
    r = m*(d//3)
    size = 2*d+1
    t = size*types*q
    perm = lambda c, x: (x+1+c) % m
    port = lambda x, c: size*x+c
    link = lambda x, j: size*x+d+1+j
    full, yes, no = ([set() for _ in range(m*size)] for _ in range(3))
    for x in range(m):
        for c in range(d+1):
            u = port(x, c)
            outside = port(perm(c, x), c)
            full[u].add(outside)
            for j in (c-1, c):
                if 0 <= j < d:
                    full[u].add(link(x, j))
            yes[u].add(outside if c == 0 else link(x, c-1))
            no[u].update(yes[u])
        for j in range(d):
            u = link(x, j)
            full[u].update([port(x, j), port(x, j+1)])
            yes[u].add(port(x, j+1))
            if j < 3*(d//3) and j % 3 != 0:
                no[u].add(port(x, j))
            if j >= 3*(d//3) or j % 3 != 1:
                no[u].add(port(x, j+1))
    parts = [i//t for i in range(m*size)]
    assert all(y <= f and b <= f for f, y, b in zip(full, yes, no))
    assert all(1 <= len(row) <= 2 for row in no)
    assert all(1 <= sum(i in row for row in no) <= 2 for i in range(len(no)))
    assert maximum(yes) == m*size and maximum(no) == m*size-r
    assert test(yes, parts, q) == (q, 1, 1)
    n, true, weak = test(no, parts, q)
    assert n == q*2**(r//q) and true == 0 and weak == 2**r
    for i in range(q):
        full_count = prod(len(row) for u, row in enumerate(full) if parts[u] == i)
        assert full_count == (2**(d+2)*3**(d-1))**(m//q) <= 3**t
    print('q types D', q, types, d, 'side', m*size, 'maximum', maximum(no),
          'pieces present', n, 'actual cliques', true, 'cross-only cliques', weak)


if __name__ == '__main__':
    small()
    for d in range(3, 15):
        assert sum(len({j+b for j, b in enumerate(bits)}) == d
                   for bits in product((0, 1), repeat=d)) == d+1
    print('link choices checked at all lengths 3..14')
    for case in [(2, 1, 3), (3, 1, 4), (2, 2, 6), (5, 1, 3)]:
        split(*case)
