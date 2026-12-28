"""Note 141. Verify the full level-three fixing tests and eliminate over F2 separately."""
from collections import Counter
from itertools import combinations, product

V = range(4)
E = tuple(combinations(V, 2))
X = range(len(E))
D = range(4)
B = (2, 0, 0, 0)
stars = [tuple(i for i in X if v in E[i]) for v in V]


def scopes(k):
    return [t for j in range(k + 1) for t in combinations(X, j)]


def restrict(x, t):
    return tuple(x[i] for i in t)


def local(x, t, demand=B):
    """Test the constraint list directly. x is a tuple on t, in increasing edge order."""
    vals = dict(zip(t, x))
    for v, s in enumerate(stars):
        if set(s) <= set(t):
            if sum(vals[i] * (1 if v == E[i][0] else -1) for i in s) % 4 != demand[v]:
                return False
    return True


def errors(x):
    e = [-b for b in B]
    for a, (u, v) in zip(x, E):
        e[u] += a
        e[v] -= a
    return tuple(a % 4 for a in e)


def rows(x, v, p):
    """Signed shifts expressed in the orientations at vertex v."""
    if p == 2:
        offsets = [((0, 1, 1), 1), ((1, 0, 1), 1), ((1, 1, 0), 1)]
    else:
        h = pow(2, -1, p)
        offsets = [((2, 0, 0), h), ((0, 2, 0), h), ((0, 0, 2), h), ((2, 2, 2), -h)]
    for offset, w in offsets:
        y = list(x)
        for i, a in zip(stars[v], offset):
            y[i] = (y[i] + (a if E[i][0] == v else -a)) % 4
        yield tuple(y), w


def marginal(table, t, p):
    sums = Counter()
    for x, w in table:
        sums[restrict(x, t)] += w
    return {a: w % p for a, w in sums.items() if w % p}


def check_tables():
    # Look up the desired lift by brute force, independently of the spanning tree proof.
    lifts = {}
    solutions = 0
    for x in product(D, repeat=len(E)):
        err = errors(x)
        solutions += not any(err)
        assert local(x, tuple(X)) == (not any(err))
        assert (sum(a // 2 for a in err) +
                sum((a % 2) * (b % 2) for a, b in combinations(err, 2))) % 2 == 1
        if sorted(err) != [0, 0, 0, 2]:
            continue
        v = err.index(2)
        for t in scopes(3):
            if len(set(t) & set(stars[v])) <= 1:
                lifts.setdefault((t, restrict(x, t)), (x, v))
    assert solutions == 0
    allowed = {(t, a) for t in scopes(3) for a in product(D, repeat=len(t)) if local(a, t)}
    assert set(lifts) == allowed
    print(f'K4 over Z/4: {4**len(E)} complete assignments, {solutions} solutions')
    print('Initial partial solutions by scope size:', *(sum(len(t) == j for t, a in allowed)
                                                        for j in range(4)))
    for p in (2, 3, 5):
        for (t, a), (x, v) in lifts.items():
            table = list(rows(x, v, p))
            for u in scopes(3):
                m = marginal(table, u, p)
                assert sum(m.values()) % p == 1
                assert all((u, b) in allowed for b in m)
                if t == u:
                    assert m == {a: 1}
            # Consistency follows from each marginal being computed on the same table.
        print(f'F{p}: {len(allowed)} of {len(allowed)} targets fixed, '
              f'{len(allowed) * len(scopes(3))} supported marginals')


def eliminate(k, demand=B):
    # No use of lifts or the carry argument. Unsupported columns are zero by definition.
    columns = {(t, a): 0 for t in scopes(k) for a in product(D, repeat=len(t)) if local(a, t, demand)}
    for j, col in enumerate(columns):
        columns[col] = 1 << j
    pivots = {}

    def add(row):
        while row:
            h = row.bit_length()
            if h not in pivots:
                pivots[h] = row
                return
            row ^= pivots[h]

    for t in scopes(k - 1):
        for a in product(D, repeat=len(t)):
            for i in X:
                if i in t:
                    continue
                u = tuple(sorted(t + (i,)))
                j = u.index(i)
                row = columns.get((t, a), 0)
                for b in D:
                    row ^= columns.get((u, a[:j] + (b,) + a[j:]), 0)
                add(row)
    if demand != B:
        # Express every column as a linear form in free coordinates of the kernel.
        forms = {}
        for col, bit in columns.items():
            i = bit.bit_length()
            if i in pivots:
                rest, forms[i] = pivots[i] ^ bit, 0
                while rest:
                    forms[i] ^= forms[rest.bit_length()]
                    rest ^= 1 << (rest.bit_length()-1)
            else:
                forms[i] = bit
        # A target can be fixed precisely when its form is independent of all
        # other forms on that scope. Track a basis of dependencies with bit sets.
        fixed = set()
        for t in scopes(k):
            group = [col for col in columns if col[0] == t]
            basis, dependent = {}, 0
            for j, col in enumerate(group):
                row, used = forms[columns[col].bit_length()], 1 << j
                while row and row.bit_length() in basis:
                    old, indices = basis[row.bit_length()]
                    row ^= old
                    used ^= indices
                if row:
                    basis[row.bit_length()] = row, used
                else:
                    dependent |= used
            fixed.update(col for j, col in enumerate(group) if not dependent >> j & 1)
        sols = [x for x in product(D, repeat=len(E)) if local(x, tuple(X), demand)]
        extended = {(t, restrict(x, t)) for x in sols for t in scopes(k)}
        assert fixed == extended and len(fixed) < len(columns)
        print(f'Zero demands, F2 level {k}: {len(sols)} solutions, {len(columns)} targets, '
              f'{len(fixed)} fixable, {len(extended)} extendable, identical sets')
        return
    rank = len(pivots)
    add(columns[(), ()])
    # Fixing the empty tuple at one is possible iff its row is independent.
    possible = len(pivots) > rank
    print(f'F2 level {k}: {len(columns)} columns, marginal rank {rank}, '
          f'rank with normalization row {len(pivots)}, feasible {possible}')
    assert possible == (k == 3)


if __name__ == '__main__':
    assert __debug__
    check_tables()
    eliminate(3)
    eliminate(4)
    eliminate(4, (0, 0, 0, 0))
