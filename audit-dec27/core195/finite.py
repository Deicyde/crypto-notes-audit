"""Finite right actions on sheets, plus small prime-field grid equations.

The exhaustive part covers every ordered pair of base permutations with a
transitive p-group image at the three indicated degrees, and all four binary
charge assignments. Larger cases use named pairs. The grids are toy fields,
not the paper's large fields, and none of the tests proves a limit.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import permutations, product

if not __debug__:
    raise RuntimeError("enable Python assertions")


def inverse(g):
    out = [-1]*len(g)
    for i, j in enumerate(g):
        assert 0 <= j < len(g) and out[j] == -1
        out[j] = i
    return tuple(out)


def follow(a, b):
    """Apply a and then b, in word order."""
    return tuple(b[i] for i in a)


def p_power(n, p):
    assert n > 0
    while n % p == 0:
        n //= p
    return n == 1


def closure(gens, charges, modulus):
    """Check all labelled edges in the image, including edges to old elements.

    Each element is reached by a representative word. Agreement on every
    edge implies by induction that every word gives its recorded residue.
    """
    one = tuple(range(len(gens[0])))
    seen = {one: 0}
    todo = deque([one])
    while todo:
        a = todo.popleft()
        for b, charge in zip(gens, charges, strict=True):
            ab = follow(a, b)
            residue = (seen[a] + charge) % modulus
            if ab not in seen:
                seen[ab] = residue
                todo.append(ab)
            else:
                assert seen[ab] == residue
    assert seen[one] == 0
    return seen


def orbit(gens):
    points, todo = {0}, [0]
    while todo:
        v = todo.pop()
        for g in gens:
            if g[v] not in points:
                points.add(g[v])
                todo.append(g[v])
    return sorted(points)


def lift(g, q, bit):
    """Point (i,z) has number i*q+z. The departure sheet determines the charge."""
    return tuple(g[i]*q + (z + bit*(i == 0)) % q
                 for i in range(len(g)) for z in range(q))


def restrict(g, component):
    local = {x: i for i, x in enumerate(component)}
    return tuple(local[g[x]] for x in component)


def test_pair(pair, p, m, stats):
    D, q = len(pair[0]), p**m
    if len(orbit(pair)) != D:
        return
    base = closure(pair, (0, 0), 1)
    if not p_power(len(base), p):
        return
    stats["pairs"] += 1
    # In a transitive faithful image, a normal point stabilizer is trivial.
    nonnormal = len(base) > D
    assert nonnormal == any(g[0] == 0 and g != tuple(range(D)) for g in base)
    stats["nonnormal"] += int(nonnormal)
    for chi in product((0, 1), repeat=2):
        moves = tuple(lift(g, q, c) for g, c in zip(pair, chi, strict=True))
        undos = []
        for g, c, f in zip(pair, chi, moves, strict=True):
            back = inverse(g)
            undo = tuple(back[i]*q + (z - c*(back[i] == 0)) % q
                         for i in range(D) for z in range(q))
            assert undo == inverse(f)
            undos.append(undo)
            for new, old in ((f, lift(g, q, 0)), (undo, lift(back, q, 0))):
                delta = sum(x != y for x, y in zip(new, old, strict=True))
                assert Fraction(delta, D*q) == Fraction(c if q > 1 else 0, D)
        signed = moves + tuple(undos)
        component = orbit(signed)
        translates = set()
        for shift in range(q):
            tr = tuple(i*q + (z+shift) % q for i in range(D) for z in range(q))
            assert all(follow(g, tr) == follow(tr, g) for g in signed)
            translates.add(frozenset(tr[v] for v in component))
        assert set.union(*(set(C) for C in translates)) == set(range(D*q))
        assert sum(map(len, translates)) == D*q
        assert len(translates) == (1 if any(chi) else q)
        assert set(i*q for i in range(D)) <= set(component)
        stats["disconnected"] += int(len(translates) > 1)
        for g, c, f in zip(pair, chi, moves, strict=True):
            if c:
                # The base cycle through 0 increments the fiber just once.
                i, w = g[0], f[0]
                while i != 0:
                    i, w = g[i], f[w]
                assert w == 1 % q
        action = tuple(restrict(g, component) for g in signed)
        image = closure(action, chi + tuple(-c for c in chi), q)
        assert len(image) % len(base) == 0
        assert p_power(len(image), p) and len(image) <= len(base)*q**D
        # Independently recover the charge from the images of the zero labels.
        # This detects the permutation kernel, not just the stabilizer of 0.
        starts = [component.index(i*q) for i in range(D)]
        for perm, residue in image.items():
            targets = [component[perm[i]] for i in starts]
            assert tuple(x//q for x in targets) in base
            assert sum(x % q for x in targets) % q == residue
        assert set(image.values()) == (set(range(q)) if any(chi) else {0})
        stats["point_only"] += int(any(g[0] == 0 and r != 0 for g, r in image.items()))
        stats["lifts"] += 1
        stats["images"] += len(image)
        stats["max"] = max(stats["max"], len(image))


def rotation(D):
    return tuple((i+1) % D for i in range(D))


def report(p, D, m, named=None):
    stats = Counter()
    pairs = product(permutations(range(D)), repeat=2) if named is None else [named]
    for pair in pairs:
        test_pair(pair, p, m, stats)
    assert stats["pairs"] and stats["lifts"] == 4*stats["pairs"]
    assert stats["disconnected"] == (stats["pairs"] if m else 0)
    if D == 4:
        assert stats["nonnormal"] > 0
    if D > 1 and m:
        assert stats["point_only"] > 0
    print("all" if named is None else "named", "p D m", p, D, m,
          "pairs", stats["pairs"], "nonnormal", stats["nonnormal"],
          "lifts", stats["lifts"], "disconnected", stats["disconnected"],
          "images total/max", stats["images"], stats["max"],
          "lifts with nonzero stabilizer residue", stats["point_only"])


def rank(rows, p):
    """Sparse Gaussian elimination over the prime field."""
    pivots = {}
    for row in rows:
        x = row.copy()
        while x:
            j = min(x)
            a = x[j]
            if j not in pivots:
                inv = pow(a, -1, p)
                pivots[j] = {i: v*inv % p for i, v in x.items()}
                break
            for i, v in pivots[j].items():
                z = (x.get(i, 0)-a*v) % p
                if z:
                    x[i] = z
                else:
                    x.pop(i, None)
    return len(pivots)


def grid(p, d, m):
    """Toy version of tex/proof.tex lines 25-34, with q_field=p and D=p.

    Only the crossing (p-1,p-1) rotates the base. Charge precisely the
    crossings in J x J, J={1,...,floor(p/2)}, on departure from sheet 0.
    """
    D, q = p, p**m
    J = set(range(1, p//2 + 1))

    def equations(copies, lifted):
        rows = []
        for a, b in product(range(p), repeat=2):
            g = rotation(D) if a == b == p-1 else tuple(range(D))
            move = lift(g, copies, int(lifted and a in J and b in J))
            for u, v in enumerate(move):
                row = {}
                for k in range(d+1):
                    row["Y", a, k, u] = pow(b, k, p)
                    row["X", b, k, v] = -pow(a, k, p) % p
                rows.append({j: val for j, val in row.items() if val})
        return rows

    base = equations(1, False)
    old, new = equations(q, False), equations(q, True)
    changed = sum(x != y for x, y in zip(old, new, strict=True))
    assert changed == q*len(J)**2
    width = 2*p*(d+1)*D
    base_dim = width - rank(base, p)
    old_dim, new_dim = (q*width-rank(rows, p) for rows in (old, new))
    assert old_dim == q*base_dim
    assert 0 < old_dim - new_dim <= changed
    assert d != 0 or base_dim == new_dim == 1
    print("toy grid p degree m", p, d, m, "changed rows", changed, "of", len(new),
          "nullities base/copied/lift", base_dim, old_dim, new_dim,
          "per sheet base/lift", Fraction(base_dim, D), Fraction(new_dim, D*q))


for prime, sheets in [(2, 2), (2, 4), (3, 3)]:
    report(prime, sheets, 1)
# The 4-cycle and reflection generate the order-eight action on a square.
square = (rotation(4), (0, 3, 2, 1))
report(2, 4, 0, square)
report(2, 4, 2, square)
for prime, power in [(3, 2), (5, 1)]:
    report(prime, prime, power, (rotation(prime), tuple(range(prime))))

a, b = lift(rotation(4), 4, 0), lift(tuple(range(4)), 4, 1)
word = follow(follow(a, b), inverse(a))
assert word[0] == 0 and word[12] == 13
print("stabilizer example D=4 modulus=4: a b a^-1 fixes (0,0), sends (3,0) to (3,1), residue 1")
for params in [(3, 0, 1), (5, 1, 1)]:
    grid(*params)
