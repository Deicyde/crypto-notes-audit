"""Direct elimination and an independent affine-form pruning test."""
from itertools import combinations, product


def start(p, n, k, equations):
    ans = {}
    for size in range(min(k, n)+1):
        for u in combinations(range(n), size):
            tests = [(tuple((u.index(i), a) for i, a in row), b)
                     for row, b in equations if all(i in u for i, a in row)]
            ans[u] = [x for x in product(range(p), repeat=size)
                      if all(sum(x[i]*a for i, a in row) % p == b % p for row, b in tests)]
    return ans


def drops(A):
    for u in A:
        for j in range(len(u)):
            v = u[:j]+u[j+1:]
            index = {x: i for i, x in enumerate(A[v])}
            yield u, v, [index[x[:j]+x[j+1:]] for x in A[u]]


def elimination(A, q):
    # The homogeneous marginal system is generated as a row space.
    # A unit vector at y belongs to the projection of the nullspace
    # exactly if every row supported on that scope vanishes at y.
    by_scope = {}
    dim = 0
    for u, xs in A.items():
        by_scope[u] = list(range(dim, dim+len(xs)))
        dim += len(xs)

    def insert(row, piv):
        while row:
            j = min(row)
            if j not in piv:
                z = pow(row[j], -1, q)
                piv[j] = {i: (a*z) % q for i, a in row.items()}
                return
            b = row[j]
            for i, a in piv[j].items():
                w = (row.get(i, 0)-b*a) % q
                if w:
                    row[i] = w
                else:
                    row.pop(i, None)

    piv = {}
    for u, v, drop in drops(A):
        rows = [{i: q-1} for i in by_scope[v]]
        for j, i in enumerate(drop):
            rows[i][by_scope[u][j]] = 1
        for row in rows:
            insert(row, piv)
    # Express every coordinate as a form on the free variables.
    coord = {}
    for j in range(dim-1, -1, -1):
        if j not in piv:
            coord[j] = {j: 1}
            continue
        z = {}
        for i, a in piv[j].items():
            if i != j:
                for r, b in coord[i].items():
                    z[r] = (z.get(r, 0) - a*b) % q
        coord[j] = {i: a for i, a in z.items() if a}
    out = {}
    for u, ids in by_scope.items():
        # Span of possible local tables, one contribution per free coordinate.
        vectors = {}
        for j, col in enumerate(ids):
            for i, a in coord[col].items():
                vectors.setdefault(i, {})[j] = a
        span = {}
        for row in vectors.values():
            insert(row, span)
        out[u] = []
        for j, x in enumerate(A[u]):
            old = len(span)
            copy = dict(span)
            insert({j: 1}, copy)
            if len(copy) == old:
                out[u].append(x)
    return out


def graph(A, p):
    if not all(A.values()):
        return {u: [] for u in A}
    parent = {}
    nodes = {}
    for u, xs in A.items():
        nodes[u] = {tuple((sum(a*b for a,b in zip(x,c))+d) % p for x in xs)
                    for c in product(range(p), repeat=len(u)) for d in range(p)}
        assert len(nodes[u]) == p*len(xs)
        for f in nodes[u]:
            parent[u, f] = (u, f)

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for u, v, drop in drops(A):
        for f in nodes[v]:
            a, b = find((u, tuple(f[i] for i in drop))), find((v, f))
            parent[a] = b
    out = {}
    for u, xs in A.items():
        out[u] = []
        for i, x in enumerate(xs):
            forced = {}
            for f in nodes[u]:
                if forced.setdefault(find((u,f)), f[i]) != f[i]:
                    break
            else:
                out[u].append(x)
    return out


def exercise(p, n, k, equations, description):
    wrong = [q for q in [2, 3, 5] if q != p]
    A = start(p, n, k, equations)
    sol = start(p, n, n, equations)[tuple(range(n))]
    true = {u: sorted({tuple(s[i] for i in u) for s in sol}) for u in A}
    assert elimination(A,p) == true
    assert elimination(true,p) == true
    counts = [sum(map(len,A.values()))]
    while True:
        B = graph(A,p)
        for q in wrong:
            assert elimination(A,q) == B, (description, p, q)
        if B == A:
            break
        counts.append(sum(map(len,B.values())))
        assert counts[-1] < counts[-2]
        A = B
    print(description, 'p', p, 'k', k, 'solutions', len(sol), 'other fields', wrong, 'counts', counts)
    return counts


def k4():
    edges = list(combinations(range(4),2))
    return [([(j, 1 if u == a else -1) for j, (a,b) in enumerate(edges) if u in (a,b)],
             int(u==0)) for u in range(4)]


for p in (2,3,5):
    cycle = [([(0,1),(1,-1)],0), ([(1,1),(2,-1)],0), ([(2,1),(0,-1)],1)]
    assert exercise(p, 3, 2, cycle, 'cycle')[-2:] == [1,0]
    exercise(p, 3, 2, cycle[:2], 'path')
    exercise(p, 3, 2, cycle[:2]+[([(1,1)],1)], 'pinned path')
    exercise(p, 3, 2, [([(1,1),(1,-1)],1)], 'repeated name')
    if p <= 3:
        for level in (3,4):
            exercise(p, 6, level, k4(), 'K4 flow')


def directions(p, d):
    xs = list(product(range(p), repeat=d))
    slopes = [a for a in xs if any(a) and next(t for t in a if t) == 1]
    forms = [[sum(t*u for t,u in zip(a,x)) % p for x in xs] for a in slopes]
    assert len(slopes)*(p-1)+1 == len(xs)
    for test in range(4):
        targets = [None if (j+test)%4 == 0 else (j*j+test)%p for j in range(len(slopes))]
        w = [1+sum(p*(f[i]==t)-1 for f,t in zip(forms,targets) if t is not None)
             for i in range(len(xs))]
        assert sum(w) == len(xs)
        for f,t in zip(forms,targets):
            sums = [sum(a for a,y in zip(w,f) if y==z) for z in range(p)]
            assert sums == [len(xs)//p if t is None else len(xs)*(t==z) for z in range(p)]
    for a in range(len(xs)):
        for b in range(len(xs)):
            assert 1+sum(p*(f[a]==f[b])-1 for f in forms) == len(xs)*(a==b)
    print('inversion p', p, 'dim', d, 'directions', len(slopes), 'four mass patterns and all pairs')


for prime in (2,3,5):
    for dimension in range(4):
        directions(prime, dimension)
