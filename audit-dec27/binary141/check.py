"""Exact checks on the four-equation example. Run as python3 -I -B check.py."""
from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run with assertions enabled")

V = tuple(range(4))
edges = tuple(combinations(V, 2))
names = {v: tuple(e for e in edges if v in e) for v in V}


def sign(v, e):
    return 1 if v == e[0] else -1


def edge(u, v):
    return tuple(sorted((u, v)))


def equation(v, x, p):
    return sum(sign(v, e) * x[e] for e in names[v]) % p == int(v == 0)


def subsets(universe, k):
    for n in range(k+1):
        yield from combinations(universe, n)


def code(p):
    D = tuple(product(range(p), repeat=2))
    out = {}
    for v in V:
        i, j, k = names[v]
        out[v] = {}
        for a, b in D:
            c = sign(v, k) * (int(v == 0) - sign(v, i)*a - sign(v, j)*b) % p
            row = {i: a, j: b, k: c}
            assert equation(v, row, p)
            out[v][a, b] = row
    return D, out


def fit(tables):
    checks = 0
    for U, rows in tables.items():
        for j in range(len(U)):
            totals = Counter()
            for tup, m in rows.items():
                totals[tup[:j] + tup[j+1:]] += m
            assert totals == tables[U[:j] + U[j+1:]]
            checks += 1
    return checks


def push(p):
    # At k=1 use old tables up to 4 variables, with p^4 rows counting repetitions.
    # Every visible equation is a star and no scope contains two stars.
    old = {}
    for U in subsets(edges, 4):
        stars = [v for v in V if set(names[v]) <= set(U)]
        assert len(stars) <= 1
        good = [x for x in product(range(p), repeat=len(U))
                if all(equation(v, dict(zip(U, x)), p) for v in stars)]
        m, rem = divmod(p**4, len(good))
        assert not rem and p**6 % m == 0
        old[U] = Counter(dict.fromkeys(good, m))
    a = fit(old)
    new = {}
    for T in subsets(V, 2):
        U = tuple(sorted({e for v in T for e in names[v][:2]}))
        rows = Counter()
        for x, m in old[U].items():
            row = dict(zip(U, x))
            y = tuple(tuple(row[e] for e in names[v][:2]) for v in T)
            rows[y] += m
            assert rows[y] == m and p**6 % rows[y] == 0
        assert len(rows) == len(old[U]) and sum(rows.values()) == p**4
        new[T] = rows
    b = fit(new)
    print(f"p={p} | k=1, p^4 rows | {a} original and {b} pushed restriction identities, all counts preserved")


def k4(p):
    D, values = code(p)
    pairs = {}
    for u, v in edges:
        e = (u, v)
        pairs[e] = [(a, b, values[u][a][e]) for a, b in product(D, repeat=2)
                    if values[u][a][e] == values[v][b][e]]
        assert len(pairs[e]) == p**3
    fibers = {(v, e, t): [a for a in D if values[v][a][e] == t]
              for v in V for e in names[v] for t in range(p)}
    assert all(len(group) == p for group in fibers.values())
    targets = [{}] + [{v: a} for v in V for a in D] + [
        {u: a, v: b} for (u, v), rows in pairs.items() for a, b, _ in rows]
    weight = p*p
    negative = 0
    conflicts = 0
    for z in targets:
        pinned = {}
        for v in z:
            for e, t in values[v][z[v]].items():
                assert pinned.setdefault(e, t) == t
        singleton = {}
        for v in V:
            if v in z:
                singleton[v] = {a: weight * int(a == z[v]) for a in D}
            else:
                singleton[v] = {a: 1 + sum(p * (values[v][a][e] == pinned[e]) - 1
                                          for e in names[v] if e in pinned) for a in D}
            assert sum(singleton[v].values()) == weight
            if v in z:
                assert all(singleton[v][a] == weight * int(a == z[v]) for a in D)
        for e in edges:
            u, v = e
            left, right = singleton[u], singleton[v]
            totals = [weight * int(t == pinned[e]) if e in pinned else p for t in range(p)]
            def anchors(w, mu):
                result = []
                for t in range(p):
                    f = fibers[w, e, t]
                    assert sum(mu[a] for a in f) == totals[t]
                    result.append(z[w] if w in z and z[w] in f else f[0])
                return result
            A, B = anchors(u, left), anchors(v, right)
            row_sum, col_sum = dict.fromkeys(D, 0), dict.fromkeys(D, 0)
            for a, b, t in pairs[e]:
                m = ((left[a] if b == B[t] else 0) + (right[b] if a == A[t] else 0)
                     - (totals[t] if a == A[t] and b == B[t] else 0))
                row_sum[a] += m
                col_sum[b] += m
                negative += int(m < 0)
                if u in z and v in z:
                    assert m == weight * int(a == z[u] and b == z[v])
            assert row_sum == left and col_sum == right
        if len(z) == 2:
            # A fixed pair has a unique extension to either three-variable scope.
            u, v = sorted(z)
            w, t = sorted(set(V) - set(z))
            def extend(l):
                possible = [a for a in D if all(values[l][a][edge(l, b)] == pinned[edge(l, b)]
                                                 for b in (u, v))]
                assert len(possible) == 1
                return values[l][possible[0]][edge(w, t)]
            assert extend(w) != extend(t)
            conflicts += 1
    assert len(targets) == 1 + 4*p**2 + 6*p**3
    assert conflicts == 6*p**3 and negative
    print(f"p={p} | k=2, {len(targets)} targets, denominator {weight}, {negative} negative pair entries | "
          f"k=3, {conflicts} conflicting pair targets")


def repeated(p):
    # Equal-name constraints within one code variable must read the same value.
    # x+y+z=1, with all five partitions of the three positions.
    total = 0
    for pattern in ((0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2)):
        old = {tuple(x[j] for j in pattern)
               for x in product(range(p), repeat=max(pattern)+1)
               if sum(x[j] for j in pattern) % p == 1}
        new = set()
        for a, b in product(range(p), repeat=2):
            t = a, b, (1-a-b) % p
            if all(pattern[i] != pattern[j] or t[i] == t[j] for i, j in combinations(range(3), 2)):
                new.add(t)
        assert old == new
        total += len(old)
    print(f"p={p} | all five occurrence partitions, {total} legal triples after self-constraints")


for prime in (2, 3, 5, 7):
    repeated(prime)
    push(prime)
    k4(prime)
