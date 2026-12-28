"""Finite independent checks for the subformula, projection and sharpness arguments."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Use Python without optimization")


def some_subsets(n):
    return [tuple(i for i in range(n) if s >> i & 1) for s in range(1 << n)]


def points(condition):
    return sum(1 << x for x in range(8) if condition(x))


def positive(l):
    return all(0 <= i < 3 and b in (0, 1) for i, b in l)


def clause(l):
    assert positive(l)
    return (sum(1 << i for i, _ in l),
            points(lambda x: any((x >> i) & 1 == b for i, b in l)))


def union(words):
    acc = 0
    for w in words:
        acc |= w
    return acc


def agree(mask, xs):
    return union(1 << (x & mask) for x in range(8) if xs >> x & 1)


# All 3-variable CNFs of up to four distinct nontautological clauses, including
# the empty clause. Compute a worst-deficiency set by brute force, independently
# of the matching algorithm. Check every division into the two proof sides.
clauses = [clause(tuple((i, b) for i, b in enumerate(row) if b != -1))
           for row in product((-1, 0, 1), repeat=3)]
assert len(set(clauses)) == 27
seen = unsat = splits = touched = 0
for k in range(1, 5):
    runs = some_subsets(k)
    for F in combinations(clauses, k):
        seen += 1
        sat = [255 ^ union(255 ^ F[j][1] for j in J) for J in runs]
        if sat[-1]:
            continue
        unsat += 1
        supports = [union(F[j][0] for j in J) for J in runs]
        i = max(range(1 << k), key=lambda i: i.bit_count()-supports[i].bit_count())
        t = supports[i]
        assert t.bit_count() < i.bit_count() and not sat[i]
        outside = sat[(1 << k) - 1 - i]
        assert any(all(outside >> (x & t | a & ~t) & 1 for x in range(8)) for a in range(8))
        touched += int(i < (1 << k)-1)
        for a, left in enumerate(sat):
            b = (1 << k)-1-a
            r = supports[i & a] & supports[i & b]
            assert agree(r, left) & agree(r, sat[b]) == 0
            splits += 1
print("CNFs", seen, "unsatisfiable", unsat, "proper reductions", touched, "splits", splits)

# Build false sets by arbitrary intersections of affine equations, including
# constant equations. Store one equation presentation for each such set.
def zeros(expr):
    return points(lambda x: all((x & m).bit_count() % 2 == b for m, b in expr))


affine = {255: ()}
for m, b in product(range(8), range(2)):
    for xs, row in list(affine.items()):
        row2 = row + ((m, b),)
        affine.setdefault(zeros(row2), row2)
assert len(affine) == 52
relations = [(x, y, z) for x, y, z in product(affine, repeat=3) if not z & ~(x | y)]
checks = drops = 0
for t, a in product(range(8), repeat=2):
    if a & t:
        continue
    projected = {}
    for xs, row in affine.items():
        reduced = [(m & t, b ^ ((m & a).bit_count() % 2)) for m, b in row]
        projected[xs] = zeros(reduced)
        assert projected[xs] == points(lambda x: xs >> ((x & t) | a) & 1)
    for x, y, z in relations:
        P, Q, C = projected[x], projected[y], projected[z]
        checks += 1
        if C:
            assert (P or Q) and not C & ~(P | Q)
            if not P or not Q:
                assert not C & ~(P or Q)
                drops += 1
print("affine false sets", len(affine), "semantic triples", len(relations),
      "projections", checks, "one premise survives with nontrivial conclusion", drops)

# A is the conjunction of all positive units. B is one negative clause.
# The chain removes a negative literal at every resolution step.
for n in range(1, 13):
    mask = (1 << n)-1
    for x in range(1 << n):
        old = bool(mask & ~x)
        assert old == (x != mask)
        for j in range(n):
            new = bool((mask >> (j+1) << (j+1)) & ~x)
            assert not (old and (x >> j & 1)) or new
            old = new
        assert not old
    for j in range(n):
        assert ((mask ^ (1 << j)) & ~(1 << j)) == (mask & ~(1 << j))
        assert mask ^ (1 << j) != mask
print("sharp AND proofs through n=12, S=25")
