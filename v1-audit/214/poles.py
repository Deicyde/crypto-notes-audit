"""Exact Laurent derivatives for the dense zero-permanent family. Standard library."""
from collections import defaultdict
from functools import lru_cache
from math import comb, factorial, prod


def numerator(rows):
    n = len(rows[0])
    terms = {(0,) * n: 1}
    for row in rows:
        more = defaultdict(int)
        for a, c in terms.items():
            for i, v in enumerate(row):
                b = a[:i] + (a[i]+1,) + a[i+1:]
                more[b] += c*v
        terms = {a: c for a, c in more.items() if c}
    return terms


def indices(n, d):
    if n == 1:
        yield (d,)
    else:
        for a in range(d+1):
            for t in indices(n-1, d-a):
                yield (a,)+t


@lru_cache(None)
def falling(m, k):
    return prod(range(m-k+1, m+1))


def derive(F, op):
    for a, c in F.items():
        v = c * prod(falling(t-2, r) for t, r in zip(a, op))
        if v:
            yield tuple(t-2-r for t, r in zip(a, op)), v


def check(n):
    row = (1,)*n
    last = row[:-1] + (1-n,)
    rows = [row]*(n-1)+[last]
    F = numerator(rows)
    assert row not in F
    assert all(rows[i][i] for i in range(n))
    for i in range(n):
        assert F[tuple(n*(j == i) for j in range(n))] == last[i]
        col = lambda a: a[:i]+a[i+1:]
        assert numerator([col(a) for a in rows[:-1]])[col(row)] == factorial(n-1)
    base = (n-1,)*n
    assert not dict(derive(F, base))
    for i in range(n):
        op = base[:i]+(n-2,)+base[i+1:]
        assert dict(derive(F, op))
    print("n", n, "Laurent terms", len(F), "least order", n*(n-1),
          "nonzero splits along last row", n)
    if n > 4:
        return
    # Sorted rows are indexed by increasing minimum derivative order.
    # Check that a square minor on the predicted survivors is triangular.
    total = rank = 0
    for d in range(n*(n-1)+3):
        ops = sorted(indices(n, d), key=min)
        assert len(ops) == comb(n+d-1, d)
        chosen = {}
        for op in ops:
            if min(op) >= n-1:
                assert not dict(derive(F, op))
                continue
            i = op.index(min(op))
            key = tuple(n*(i == j)-2-r for j, r in enumerate(op))
            assert key not in chosen
            chosen[key] = op
        for op in ops:
            if min(op) >= n-1:
                continue
            hits = [chosen[k] for k, v in derive(F, op) if k in chosen]
            assert op in hits
            assert all(t == op or min(t) > min(op) for t in hits)
        total += len(ops)
        rank += len(chosen)
    print("orders 0 through", d, "columns", total, "independent", rank,
          "zero", total-rank)
    assert total-rank == comb(n+2, 2)


for size in range(2, 10):
    check(size)


def signs(n):
    # Row and column sign changes normalize the first row and column.
    from itertools import permutations, product
    cols = list(permutations(range(n)))
    count = zero = 0
    for entries in product((-1, 1), repeat=(n-1)**2):
        rows = [(1,)*n]
        for k in range(0, len(entries), n-1):
            rows.append((1,)+entries[k:k+n-1])
        perm = sum(prod(rows[i][j] for i, j in enumerate(σ)) for σ in cols)
        F = numerator(rows)
        assert F.get((1,)*n, 0) == perm
        target = {(-n,)*n: perm*((-1)**(n-1)*factorial(n-1))**n} if perm else {}
        assert dict(derive(F, (n-1,)*n)) == target
        if perm == 0:
            zero += 1
            for i in range(n):
                op = tuple(n-1-(i == j) for j in range(n))
                assert dict(derive(F, op))
        count += 1
    print("normalized sign matrices", n, "tested", count, "permanent zero", zero)


for size in range(2, 5):
    signs(size)


def arrangements(n):
    # Representatives of nonzero ternary rows up to row sign.
    from itertools import combinations, permutations, product
    vectors = [a for a in product((-1, 0, 1), repeat=n)
               if next((x for x in a if x), 0) == 1]
    eye = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    perms = list(permutations(range(n)))
    sign = {s: (-1)**sum(x > y for i, x in enumerate(s) for y in s[i+1:])
            for s in perms}
    op = (n-1,)*n
    common = ((-1)**(n-1)*factorial(n-1))**n
    checked = mono = bases = 0
    for A in product(vectors, repeat=n):
        if not any(all(A[i][j] for i, j in enumerate(s)) for s in perms):
            continue
        forms = eye+list(A)
        original = None
        different = False
        for B in combinations(range(2*n), n):
            det = sum(sign[s]*prod(forms[i][j] for i, j in zip(B, s)) for s in perms)
            if not det:
                continue
            F = numerator([v for k, v in enumerate(forms) if k not in B])
            residue = F.get((1,)*n, 0)
            image = {(-n,)*n: common*residue} if residue else {}
            assert dict(derive(F, op)) == image
            if original is None:
                original = F
                key = next(iter(F))
            different |= F.keys() != original.keys() or any(
                c*original[key] != F[key]*original[a] for a, c in F.items())
            bases += 1
        one = all(row in eye for row in A)
        assert one != different
        mono += int(one)
        checked += 1
    print("normalized ternary matrices", n, "admissible", checked,
          "one nonzero per row", mono, "basis fractions", bases)


for size in range(1, 4):
    arrangements(size)
