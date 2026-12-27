"""Local permutation and count checks for Note 193. Run with Python 3, without -O."""
from fractions import Fraction as F
from itertools import permutations, product


def cycle_types(n, lo=1):
    if not n:
        yield ()
    for size in range(lo, n + 1):
        for rest in cycle_types(n - size, size):
            yield (size,) + rest


def representative(parts):
    tau = []
    for k in parts:
        i = len(tau)
        tau.extend([*range(i + 1, i + k), i])
    return tuple(tau)


def inv(s):
    out = [0] * len(s)
    for i, j in enumerate(s):
        out[j] = i
    return tuple(out)


def pairing(tau):
    return [(i, j) for i, j in enumerate(tau) if i < j and tau[j] == i]


def correct(tau, sigma, pairs):
    """Choose a paired action, measured on all endpoints of actual 2-cycles."""
    points = {x for p in pairs for x in p}
    failures = {x for x in range(len(tau)) if tau[sigma[x]] != sigma[tau[x]]}
    outgoing = {x for x in points if sigma[x] not in points}
    incoming = {x for x in range(len(tau)) if x not in points and sigma[x] in points}
    assert len(outgoing) == len(incoming)
    for crossing in [outgoing, incoming]:
        assert {tau[x] for x in crossing - failures} <= crossing & failures
    good = {x: sigma[x] for x in points - outgoing - failures}
    assert all(good[tau[x]] == tau[y] for x, y in good.items())
    missing = [p for p in pairs if p[0] not in good]
    free = [p for p in pairs if p[0] not in good.values()]
    assert len(free) == len(missing)
    assert 2 * len(missing) <= len(failures)
    one_sided = any((x in failures) != (y in failures) for x, y in missing)
    for (x, y), (a, b) in zip(missing, free):
        good[x], good[y] = a, b
    assert set(good.values()) == points
    assert all(good[tau[x]] == tau[y] for x, y in good.items())
    defect = sum(y != sigma[x] for x, y in good.items())
    assert defect <= len(failures)
    return good, defect, len(failures), one_sided


def all_edges():
    total = half = 0
    for n in range(1, 8):
        for parts in cycle_types(n):
            t = representative(parts)
            pairs = pairing(t)
            assert sum(t[x] == x or t[t[x]] != x for x in range(n)) + 2 * len(pairs) == n
            for s in permutations(range(n)):
                _, _, _, one_sided = correct(t, s, pairs)
                total += 1
                half += one_sided
    print(f"n=1..7, tau by cycle type and all sigma: {total} tests, {half} with a one-sided failure")
    # A proper subset of the 2-cycles breaks the proposed improvement.
    t = representative((2, 2))
    s = (2, 3, 0, 1)
    assert all(s[t[x]] == t[s[x]] for x in range(4))
    assert all(s[x] not in (0, 1) for x in (0, 1))
    print("n=4, keep only (01) in (01)(23): commutation errors = 0, forced defect = 2")
    t = representative((2, 2, 4))
    s = (4, 5, 6, 7, 0, 1, 2, 3)
    _, d, c, one_sided = correct(t, s, pairing(t))
    assert d == c == 4 and one_sided
    print(f"n=8, (01)(23)(4567), exchange halves: corrected defect = commutation errors = {c}")


def triangles():
    n = 4
    tests = overlap = order = 0
    for parts in cycle_types(n):
        t = representative(parts)
        pairs = pairing(t)
        location = {x: (j, b) for j, pair in enumerate(pairs) for b, x in enumerate(pair)}
        actions = []
        for s in permutations(range(n)):
            g, d, _, _ = correct(t, s, pairs)
            action = [location[g[x]] for x, _ in pairs]
            assert all(location[g[y]] == (k, b ^ 1)
                       for (_, y), (k, b) in zip(pairs, action))
            actions.append((s, inv(s), action, d))
        for (s, si, p, d), (u, ui, q, e), (v, vi, r, f) in product(actions, repeat=3):
            for c in [0, 1]:
                target = t if c else tuple(range(n))
                ti = inv(target)
                errs = sum(v[u[s[x]]] != target[x] for x in range(n))
                assert errs == sum(si[ui[vi[x]]] != ti[x] for x in range(n))
                order += errs != sum(s[u[v[x]]] != target[x] for x in range(n))
                M = D = union = bad = 0
                for j, (x, y) in enumerate(pairs):
                    a, i = p[j]
                    b, k = q[a]
                    z, l = r[b]
                    opened = z != j
                    wrong = i ^ k ^ l != c
                    M += opened
                    D += wrong
                    union += opened or wrong
                    for bit, w in enumerate((x, y)):
                        bad += pairs[z][bit ^ i ^ k ^ l] != target[w]
                assert M + D <= 2 * union == bad <= errs + d + e + f
                overlap += M + D > union
                tests += 1
    assert overlap and order
    print(f"n=4, all representative tau, edge triples and lamp values: {tests} tests")
    print(f"overlapping closure and lamp failures: {overlap}, naive reversal changes defect: {order}")


def margins():
    rho = (1 - F(5, 256)) / 4 + 2 * (1 - F(2, 256)) / 4 - F(1, 2) - F(1, 8)
    assert rho == F(119, 1024) > F(1, 9) > F(10, 99)
    print(f"dimension margin above 1/9: {rho - F(1,9)}")
    for label, a, b, h in [("relations", 1, 1, 1), ("multiplication table", 2, 2, 3)]:
        eps = F(1, 200) if label == "relations" else F(1, 600)
        fixed = 1 - eps * (a + 2 * (3 * b + h) / rho)
        assert fixed > eps
        print(f"{label}, tolerance {eps}: fixed fraction >= {fixed} ({float(fixed):.6%})")


if __name__ == "__main__":
    all_edges()
    triangles()
    margins()
