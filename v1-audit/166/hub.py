"""Exact Boolean products for Note 166. Run with python3 -I -B hub.py."""
from collections import deque
from itertools import product


def check(k):
    # Encode a matrix in row-major order, with the first entry in bit zero.
    n = 2 * k + 1
    z = n - 1
    lanes = range(n)
    sources = set(range(k))
    targets = set(range(k, z))
    edges = sorted(product(sources, targets))
    row = (1 << n) - 1
    col = sum(1 << (n * i) for i in lanes)

    def unit(i, j):
        return 1 << (n * i + j)

    def diag(xs):
        return sum(unit(i, i) for i in xs)

    def prod(a, b):
        # An outer product for each possible intervening lane. Its rows
        # occupy disjoint groups of bits, so integer multiplication suffices.
        c = 0
        for t in lanes:
            c |= ((a >> t) & col) * (b & row)
            b >>= n
        return c

    ident = diag(lanes)
    letters = dict(S=diag(range(2, n)) | unit(0, 1) | unit(1, 0),
                   R=sum(unit(i, (i + 1) % n) for i in lanes),
                   A=ident | unit(0, 1), D=ident ^ 1)

    def evaluate(w):
        a = ident
        for s in w:
            a = prod(a, letters[s])
        return a

    # Obtain actual words by following the two distinguished lanes.
    route = {(0, 1): ''}
    todo = deque(route)
    while todo:
        p = todo.popleft()
        for s, perm in [('S', lambda i: 1-i if i < 2 else i),
                        ('R', lambda i: (i + 1) % n)]:
            q = tuple(map(perm, p))
            if q not in route:
                route[q] = route[p] + s
                todo.append(q)
    assert len(route) == n * (n - 1)
    word = {}
    for (i, j), w in route.items():
        inverse = w[::-1].replace('R', 'R' * (n - 1))
        for symbol, a in [('A', ident | unit(i, j)), ('D', ident ^ unit(i, i)),
                          ('S', (ident ^ diag([i, j])) | unit(i, j) | unit(j, i))]:
            v = inverse + symbol + w
            assert evaluate(v) == a
            word.setdefault(a, v)

    base = ident ^ unit(z, z)
    assert evaluate(word[base]) == base
    detour = {}
    tests = 0
    mixed = 0
    for u, v in edges:
        x, y = ident | unit(u, z), ident | unit(z, v)
        detour[u, v] = evaluate(word[x] + word[y])
        assert detour[u, v] == x | y | unit(u, v)
        if k == 4:
            keep = {u, v}
        else:
            keep = {a for a in sources if a >= u} | {b for b in targets if b >= v}
        left = (sources - keep) | {z}
        right = targets - keep
        def rectangle(a, b):
            return sum(unit(i, j) for i in a for j in b)
        exclude = rectangle(keep | right, left) | rectangle(right, keep)
        mask = rectangle(keep, keep)
        j = diag(keep)
        assert x & mask == y & mask == j
        assert detour[u, v] & mask == j | unit(u, v)
        # Test every induced transposition, edge insertion and deletion,
        # extended by identity, and the supported versions used in Lean.
        erase = ''.join(word[ident ^ unit(i, i)] for i in sorted(left | right))
        assert evaluate(erase) == j
        generators = [a for a in word if (a ^ ident) & ~mask == 0]
        r = len(keep)
        assert len(generators) == r + r*(r-1) + r*(r-1)//2
        for a in generators:
            assert evaluate(erase + word[a]) == a & mask
        prefix = base | sum(unit(i, t) for i, t in edges if (i, t) < (u, v))
        after = prefix | unit(u, v)
        assert prefix & mask == j and after & mask == j | unit(u, v)
        # Each deletion in the row proof is forced by a missing diagonal
        # or by an old edge incident with one of the required endpoints.
        if k == 5:
            for i in left | right:
                assert prefix & (unit(i, u) | unit(i, v) | unit(u, i) | unit(v, i)) or i == z
            assert len(left | right) == u + (v-k) + 1
        blocks = [prefix, after] + generators
        for a in blocks:
            assert not a & exclude
            for b in blocks:
                c = prod(a, b)
                assert not c & exclude and c & mask == prod(a & mask, b & mask)
                mixed += 1

        if k == 4:
            # Every possible predecessor set in every ordering.
            prior = [base]
            for p in edges:
                if p != (u, v):
                    prior += [a | unit(*p) for a in prior]
        else:
            old = sum(unit(a, b) for a, b in edges
                      if (a+b, a) < (u+v, u))
            prior = [prefix, base | old]
        for a in prior:
            b = a | unit(u, v)
            assert not b & exclude
            assert a & mask == j and b & mask == j | unit(u, v)
            assert prod(prod(a, detour[u, v]), a) == b
            assert prod(a, a) == a and prod(b, b) == b
            assert prod(a, b) == prod(b, a) == b
            tests += 1
    print(n, 'lanes,', len(word), 'elementary matrices by four-symbol words,',
          tests, 'stage transitions,', mixed, 'ordered block products')


for side in (4, 5):
    check(side)


def schedules(k):
    # For each edge and each set of predecessors, enumerate all deletions
    # respecting both endpoints. Dynamic programming tests every ordering.
    edges = list(product(range(k), repeat=2))
    choices = []
    for u, v in edges:
        options = []
        for left in range(1 << k):
            for right in range(1 << k):
                if left >> u & 1 or right >> v & 1:
                    continue
                forbidden = sum(1 << i for i, (x, y) in enumerate(edges)
                                if not (left >> x & 1 or right >> y & 1))
                options.append((forbidden, left.bit_count(), right.bit_count()))
        choices.append(options)
    budgets = list(product(range(1, k+1), repeat=2))
    table = [[0] * len(budgets) for _ in range(1 << len(edges))]
    for old, scores in enumerate(table):
        for i, options in enumerate(choices):
            if old >> i & 1:
                continue
            possible = [(a, b) for bad, a, b in options if not bad & old]
            assert possible
            dst = table[old | (1 << i)]
            for index, (p, q) in enumerate(budgets):
                gain = any(a < p and b < q for a, b in possible)
                dst[index] = max(dst[index], scores[index] + gain)
    assert table[-1] == [p*q for p, q in budgets]
    print(k, 'by', k, 'maximum counts by deletion budgets', table[-1])


schedules(3)
