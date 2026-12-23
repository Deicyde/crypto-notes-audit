"""Exact finite checks for Gates.md. Python 3.10+, standard library."""
from functools import cache
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def insert(basis, row, p):
    """Row-reduce in F_p. Record a new pivot iff the row is independent."""
    for j in range(len(row)):
        x = row[j]
        if not x:
            continue
        if j not in basis:
            inverse = pow(x, -1, p)
            basis[j] = tuple(inverse*y % p for y in row)
            return True
        row = tuple((y-x*z) % p for y, z in zip(row, basis[j]))
    return False


def prefixes(p, m=4):
    """All affine tests on m Boolean atoms. Try dependent final false line."""
    points = list(product(range(2), repeat=m))
    rows = []
    for coeff in product(range(p), repeat=m):
        for residue in range(p):
            a = tuple(int(sum(c*x for c, x in zip(coeff, point)) % p != residue)
                      for point in points)
            if not all(a):
                rows.append(a)
    rows.append((1,)*len(points))
    basis = {}
    retained = []
    indices = []
    for i, row in enumerate(rows):
        if insert(basis, row, p):
            indices.append(i)
            retained.append(row)
    # The test family spans all square-free monomials up to degree p-1 here.
    assert len(retained) == sum(comb(m, i) for i in range(min(m, p-1)+1))
    assert indices[-1] != len(rows)-1
    checked = 0
    for j, stop in enumerate(indices+[len(rows)]):
        # A NOR approximator for this prefix with t=1 and deterministic weights.
        Z = tuple(int(sum((k*j+k+1)*u[x] for k, u in enumerate(retained[:j])) % p == 0)
                  for x in range(len(points)))
        def times_Z(row):
            return tuple(a*z for a, z in zip(row, Z))
        errors = {}
        for u in retained[:j]:
            insert(errors, times_Z(u), p)
        for row in rows[:stop]:
            assert not insert(errors, times_Z(row), p)
            checked += 1
        if j == len(retained):
            assert not insert(errors, Z, p)
    print(f"p={p}, {m} atoms: {len(rows)} lines, {len(retained)} retained, "
          f"last line dependent, {checked} prefix products covered")


# Formulas use ('x', i, j) or ('node', k), ('not', A), ('or', A, B),
# ('mod0', ...), ('false',). Only MOD with residue zero occurs in this proof.
def neg(x):
    return ('not', x)


def constraints(x, y, z):
    return (neg(('mod0', z, neg(x))), neg(('mod0', z, neg(y))), neg(('mod0', x, y, neg(z))))


def val(A, point, p):
    if A[0] in ('x','node'):
        return point[A]
    if A[0] == 'false':
        return False
    if A[0] == 'not':
        return not val(A[1], point, p)
    if A[0] == 'or':
        return val(A[1], point, p) or val(A[2], point, p)
    assert A[0] == 'mod0'
    return sum(val(child, point, p) for child in A[1:]) % p == 0


@cache
def stats(A):
    if A[0] in ('x','node','false'):
        return 1, 0, frozenset()
    children = list(map(stats, A[1:]))
    size = 1+sum(s for s, _, _ in children)
    gates = frozenset().union(*(g for _, _, g in children))
    if A[0] == 'or':
        gates |= {A}
        depth = max(d+(child[0] != 'or') for child, (_,d,_) in zip(A[1:], children))
    else:
        depth = max(d for _, d, _ in children)+(A[0] == 'mod0')
    return size, depth, gates


def relation(p):
    x, y, z = [('node', k) for k in range(3)]
    good = []
    for row in product(range(2), repeat=3):
        point = dict(zip((x,y,z), row))
        if all(val(A, point, p) for A in constraints(x,y,z)):
            good.append(row)
    exact = [row for row in product(range(2), repeat=3) if row[2] == (row[0] or row[1])]
    assert (good == exact) == (p != 2)
    print(f"p={p}: three schematic constraints accept {good}")


def generate(n, p, exhaustive=False):
    assert n >= 2 and p >= 3
    variables = [('x', i, j) for i in range(n+1) for j in range(n)]
    clauses = [[('x', i, j) for j in range(n)] for i in range(n+1)]
    clauses += [[neg(('x', i, j)), neg(('x', k, j))]
                for j in range(n) for i, k in combinations(range(n+1), 2)]
    sigma, rules, proof = {}, [], []

    def subst(A):
        if A[0] == 'node':
            return sigma[A]
        if A[0] == 'x':
            return A
        return (A[0], *(subst(a) for a in A[1:]))

    for clause in clauses:
        root = clause[0]
        for y in clause[1:]:
            x = root
            root = ('node', len(sigma))
            sigma[root] = ('or', subst(x), subst(y))
            rules.extend(constraints(x, y, root))
            # These are the three sound axiom instances.
            proof.extend(constraints(subst(x), subst(y), sigma[root]))
        rules.append(root)
        proof.append(sigma[root])
    assert not any(stats(A)[2] for A in rules)
    assert [subst(A) for A in rules] == proof
    proof.append(('false',))
    size = sum(stats(A)[0] for A in proof)
    depth = max(stats(A)[1] for A in proof)
    h = len(set().union(*(stats(A)[2] for A in proof)))
    assert h == len(sigma) == (n+1)*(n-1) + n*comb(n+1, 2)
    assert depth == 2 and len(rules) == 3*h + len(clauses)
    print(f"n={n}: depth {depth}, h={h}, final schema 0 ordinary gates, "
          f"{len(rules)} premises, {size} symbols")
    if exhaustive:
        coords = variables+list(sigma)
        assignments = 0
        for bits in product(range(2), repeat=len(coords)):
            point = dict(zip(coords, bits))
            assert not all(val(A, point, p) for A in rules)
            assignments += 1
        print(f"  p={p}: final schema sound on all {assignments} assignments including independent node bits")


if __name__ == '__main__':
    for p in (2,3,5):
        prefixes(p)
    for p in (2,3,5,7):
        relation(p)
    for p in (3,5):
        generate(2, p, True)
    for n in (3,4,8,16):
        generate(n, 3)
