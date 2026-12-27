"""Small finite replay for Note 167. Run with python3 -B check.py."""
from itertools import combinations, product

# Natural numbers in an atom position stand for distinct atoms. All HF sets,
# including the Boolean values, are frozensets and distinct from the atoms.
ZERO = frozenset()
ONE = frozenset([ZERO])
v0, v1 = ("var", 0), ("var", 1)
zero, one, atoms = ("zero",), ("one",), ("atoms",)


def nodes(t):
    return 1 if t[0] == "var" else 1 + sum(map(nodes, t[1:]))


def let_nonzero(t, body):
    return ("theUnique", ("comp", body, ("pair", zero, t),
                          ("not", ("eq", v0, zero))))


def powerset(depth):
    term = ("union", ("pair", one, ("comp", ("pair", v0, v0), atoms, one)))
    # In the inner body v1 is u and v0 is v. The ranges both point at X.
    double = ("union", ("comp", ("comp", ("union", ("pair", v1, v0)),
                                  v1, one), v0, one))
    for _ in range(depth):
        term = let_nonzero(term, double)
    return term


def elems(value):
    return value if isinstance(value, frozenset) else ZERO


def value(t, domain, env=()):
    op, *args = t
    if op == "var":
        return env[args[0]]
    if op == "atoms":
        return domain
    if op == "zero":
        return ZERO
    if op == "one":
        return ONE
    if op == "comp":
        body, rng, guard = args
        return frozenset(value(body, domain, (x,) + env)
                         for x in elems(value(rng, domain, env))
                         if value(guard, domain, (x,) + env) == ONE)
    a = [value(child, domain, env) for child in args]
    if op == "pair":
        return frozenset(a)
    if op == "union":
        return frozenset(y for x in elems(a[0]) for y in elems(x))
    if op == "theUnique":
        xs = elems(a[0])
        return next(iter(xs)) if len(xs) == 1 else ZERO
    if op == "eq":
        return ONE if a[0] == a[1] else ZERO
    if op == "not":
        return ONE if a[0] == ZERO else ZERO
    raise ValueError(op)


for depth in range(4):
    term = powerset(depth)
    assert nodes(term) == 9 + 19 * depth
    for n in range(9):
        domain = frozenset(range(n))
        expected = frozenset(frozenset(xs) for k in range(min(n, 2**depth) + 1)
                             for xs in combinations(domain, k))
        actual = value(term, domain)
        assert actual == expected
        # Single-use binding also works for a false result.
        assert value(let_nonzero(term, zero), domain) == ZERO
        assert value(let_nonzero(term, one), domain) == ONE
    print(f"depth {depth}, nodes {nodes(term)}, n=0..8 passed, subsets at n=8: {len(actual)}")

# Genuine systems on four atoms. Atoms 0,1 are unknowns and 2,3 equations.
subsets = value(powerset(2), frozenset(range(4)))
for p in (2, 3, 4):
    by_membership = {tuple(sum(u in s for s in choice) for u in (0, 1))
                     for choice in product(subsets, repeat=p)}
    assert {(x % p, y % p) for x, y in by_membership} == set(product(range(p), repeat=2))
    passed = 0
    for a, b, c, d in product(range(p), repeat=4):
        matrix = ((a, b), (c, d))
        image = {tuple(sum(v[j] * row[j] for j in range(2) if row[j]) % p
                       for row in matrix) for v in by_membership}
        for r, s in product(range(p), repeat=2):
            solved = any((a*x + b*y - r) % p == (c*x + d*y - s) % p == 0
                         for x, y in product(range(p), repeat=2))
            assert solved == ((r, s) in image)
            passed += 1
    print(f"mod {p}: all {passed} two-by-two systems passed")

# The equation-only budget must work with more unknowns than equations.
# q=1 and three unknowns. Compare the minimum support for every attainable
# right-hand side to the exact integer bound 2**support <= p**q.
for p in (2, 3, 4, 6):
    vectors = list(product(range(p), repeat=3))
    max_min = 0
    for row in vectors:
        best = {}
        for vector in vectors:
            rhs = sum(a*x for a, x in zip(row, vector)) % p
            support = sum(x != 0 for x in vector)
            best[rhs] = min(best.get(rhs, 4), support)
        assert all(2**size <= p for size in best.values())
        if p == 6 and row == (2, 3, 0):
            assert best[1] == 2
        max_min = max(max_min, max(best.values()))
    print(f"mod {p}: all {p**3} one-row matrices, largest minimum support {max_min}")

# Finite check of the four-set alternative in the binary case. Atom indices
# start at 0, distinct from the empty HF set. Repeated columns and equation
# atoms are allowed. Prefix bits are bound separately under each row.
BITS = frozenset([ZERO, ONE])


def exists(domain, predicate):
    return frozenset(ZERO for v in domain if predicate(v) == ONE)


def bind_tuple(domain, k, f):
    if not k:
        return f(())
    return exists(domain, lambda x: bind_tuple(domain, k - 1, lambda rest: f((x,) + rest)))


def binary_formula(matrix, rhs, unknowns):
    rows = len(rhs)
    atoms_here = frozenset(range(unknowns + rows))
    if not atoms_here:
        return ONE

    def test_guesses(guesses):
        def bad_row(atom):
            if atom < unknowns:
                return ZERO
            q = atom - unknowns

            def verify(prefix):
                prev = 0
                for i, bit in enumerate(prefix):
                    u, c = guesses[i]
                    col = matrix[q][u] if u < unknowns else 0
                    if (bit == ONE) != (prev ^ ((c == ONE) & col)):
                        return ZERO
                    prev = int(bit == ONE)
                return ONE if prev == rhs[q] else ZERO

            return ZERO if bind_tuple(BITS, rows, verify) == ONE else ONE

        return ZERO if exists(atoms_here, bad_row) == ONE else ONE

    def bind_guesses(t):
        if len(t) == rows:
            return test_guesses(t)
        return exists(atoms_here, lambda u: exists(BITS, lambda c: bind_guesses(t + ((u, c),))))

    return bind_guesses(())


cases = 0
for unknowns in range(4):
    for rows in range(3):
        for matrix in product(list(product(range(2), repeat=unknowns)), repeat=rows):
            image = {tuple(sum(a*x for a, x in zip(row, v)) % 2 for row in matrix)
                     for v in product(range(2), repeat=unknowns)}
            for rhs in product(range(2), repeat=rows):
                assert (binary_formula(matrix, rhs, unknowns) == ONE) == (rhs in image)
                cases += 1
print(f"four-set alternative: {cases} binary systems with 0..2 rows and 0..3 unknowns passed")
