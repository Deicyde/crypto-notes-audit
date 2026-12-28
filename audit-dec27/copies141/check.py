"""Compare the four kinds of row over GF(2) on a one-element domain."""
from itertools import product, combinations


def rank(rows):
    basis = {}
    for v in rows:
        while v:
            j = v.bit_length() - 1
            if j not in basis:
                basis[j] = v
                break
            v ^= basis[j]
    return len(basis)


def test(n, k):
    # The value coordinate is the second entry of each pair. In the
    # singleton domain the support determines the entire partial assignment.
    names = range(n)
    codes = list(product(names, repeat=2*k))
    def decode(x):
        return frozenset(v for v, w in zip(x[::2], x[1::2]) if v != w)
    supports = [decode(x) for x in codes]
    assignments = sorted(set(supports), key=lambda s: (len(s), sorted(s)))
    assert set(assignments) == {frozenset(s) for j in range(k+1) for s in combinations(names, j)}
    assert supports.count(frozenset()) == n**k
    flip = [1, 0] + list(range(2, n))
    orbit = [min(x, tuple(flip[i] for i in x)) for x in codes]
    def rows_of_system(keys, ids):
        # Bit zero is reserved for the right-hand side. Bit i+1 indexes an
        # unknown. Identifying columns via 'ids' adds their coefficients.
        index = {}
        groups = {s: [0, 0] for s in assignments}
        for s, col in zip(keys, ids, strict=True):
            i = index.setdefault(col, len(index))
            for sign in range(2):
                groups[s][sign] ^= 1 << (1 + 2*i + sign)
        # Rows that differ only in the code given to their left index, or
        # the unused variable in a non-marginal row, agree identically.
        rows = set()
        for s in assignments:
            neg, pos = groups[s]
            rows.add(neg ^ pos)
            for v in names:
                rows.add((neg ^ groups[s | {v}][1]) if len(s) < k and v not in s else 0)
            rows.add(0)  # no forbidden small assignments
            rows.add((pos | 1) if not s else 0)
        return rank(v >> 1 for v in rows), rank(rows)
    plain = rows_of_system(assignments, assignments)
    repeated = rows_of_system(supports, codes)
    tied = rows_of_system(supports, supports)
    symmetric = rows_of_system(supports, orbit)
    assert plain[0] == plain[1] and plain == repeated
    if k >= 2:
        assert symmetric[1] == symmetric[0]+1
    if n == 4 and k == 1:
        assert symmetric[1] == symmetric[0]
    print(f'n={n}, k={k}, {len(codes)} codes, ranks (matrix, augmented): '
          f'base {plain}, repeated {repeated}, tied {tied}, swap-invariant {symmetric}')


for n in (3, 4, 5):
    for k in (0, 1, 2, 3):
        test(n, k)
