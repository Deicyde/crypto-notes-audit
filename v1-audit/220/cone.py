"""Exact checks for the all-injections distances in Cone.md. Python 3.9+."""
from fractions import Fraction as F
from itertools import product, combinations

colors = tuple(range(4))
sizes = (6, 6, 8, 8)
directed = tuple(m * (m - 1) for m in sizes)
assert directed == (30, 30, 56, 56) and sum(directed) == 172


def h(word, t):
    """Each entry names a distinct physical site. Its color can repeat."""
    support = set(word)
    if not word:
        return 0
    if len(word) == 1:
        return 2 - (t / 2 if word[0] < 2 else t)
    if len(support) == 1:
        return 2 + t
    if len(support) == 2 and support != {0, 1}:
        return 3 + t
    return 4 - t


def zy(s):
    def cmi(i, j, z=()):
        return s((i,) + z) + s((j,) + z) - s(z) - s((i, j) + z)
    a, b, c, d = colors
    return (cmi(a, b) + 2 * cmi(c, d, (a,)) + cmi(c, d, (b,))
            + cmi(a, c, (d,)) + cmi(a, d, (c,)) - cmi(c, d))


def score(word, t):
    return zy(lambda indices: h(tuple(word[i] for i in indices), t))


def charge(word, t, total):
    terms = [h((x, x), t) - h((x,), t) for x in word]
    return sum(w * a for w, a in zip(directed, terms)) if total else max(terms)


# All distinct subsets of four sites, after dropping the empty coordinate.
subsets = [u for k in range(1, 5) for u in combinations(colors, k)]
coeff = {}
for u in subsets:
    def coordinate(idx):
        return int(set(idx) == set(u))
    def swapped(idx):
        return coordinate(tuple((1, 0, 2, 3)[i] for i in idx))
    mi = coordinate((0,)) + coordinate((1,)) - coordinate((0, 1))
    coeff[u] = F(zy(coordinate) + zy(swapped) + mi, 2)
assert sum(map(abs, coeff.values())) == F(43, 2)
assert sum(v * h(u, F(0)) for u, v in coeff.items()) == -1
print("Averaged ZY plus half I(a;b): absolute coefficient sum", sum(map(abs, coeff.values())))

# A set has one of these profiles. Appending sites uses fresh physical
# indices, even for repeated colors. All increments are affine in t.
profiles = [()] + [(x,) for x in colors] + [(x, x) for x in colors]
profiles += [u for u in subsets if len(u) >= 2]
assert len(profiles) == 20
for t in [F(0), F(1, 50)]:
    assert max(abs(h(u, t) - h(u, F(0))) for u in profiles) == t
    for u, x, y in product(profiles, colors, colors):
        dx = h(u + (x,), t) - h(u, t)
        dyx = h(u + (y, x), t) - h(u + (y,), t)
        assert dx >= dyx >= 0
    for x, y in product(colors, repeat=2):
        if x != y:
            assert h((x, y), t) - h((y,), t) >= 1
    print("t =", t, "profiles", len(profiles), "two-site checks", len(profiles) * 16)

assignments = list(product(colors, repeat=4))
bad = [u for u in assignments if score(u, F(0)) < 0]
assert len(bad) == 4
for u in bad:
    assert set(u[:2]) == {0, 1} and set(u[2:]) == {2, 3}
    assert score(u, F(0)) == -1
# The only negative original scores are the four permutations of this form.
# The penalty slopes are constant for t >= 0. Check the exact inequalities
# after substituting 1/t = C * slope + 43/2 and dividing by t.
print("Monochrome assignments", len(assignments), "negative at t = 0", len(bad))
for total, slope in [(True, 314), (False, 2)]:
    for u in assignments:
        z0 = score(u, F(0))
        dz = score(u, F(1)) - z0
        dp = charge(u, F(1), total)
        intercept = z0 * F(43, 2) + dz
        gradient = z0 * slope + dp
        assert gradient >= 0 and intercept + 15 * gradient >= 0
        if u in bad:
            assert gradient == intercept == 0 and dp == slope
    print("Sum" if total else "Maximum", "slope", slope, "valid for all C >= 15")
    for C in ([100000] if total else [35696, 32592, 16640]):
        t = 1 / (F(43, 2) + slope * C)
        assert 0 < t <= F(1, 50)
        assert score(colors, t) + C * charge(colors, t, total) == 0
        print("  C =", C, "distance", t)
