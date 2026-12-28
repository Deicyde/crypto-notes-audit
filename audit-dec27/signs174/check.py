"""Exact finite checks for the sign-only variant of Note 174.

Run with Python 3.10+ using python3 -I -B check.py. The small tree uses
the pinned clause schema up to a fixed numbering and enumeration order.
It does not instantiate the asymptotic lower bound or a verifier compiler.
"""
from collections import Counter
from itertools import combinations, product

BITS = (0, 1)
Z, U = 0, 1


def words(d):
    return product(BITS, repeat=d)


def x(i):
    return 2 * i + 2


def y(i):
    return 2 * i + 3


def pins(bits):
    yield ((Z, 0), (U, 1))
    yield ((Z, 0), (U, 0))
    for i, b in enumerate(bits):
        yield ((x(i), 1), (y(i), 1))
        yield ((x(i), 0), (y(i), 0))
        yield ((x(i), b), (y(i), 1 - b), (Z, 1))
        yield ((x(i), 1 - b), (y(i), b), (Z, 0))


def holds(rows, a):
    return all(any(a[v] == b for v, b in c) for c in rows)


def residual(rows, fixed):
    return tuple(tuple(l for l in c if l[0] not in fixed) for c in rows
                 if not any(fixed.get(v) == b for v, b in c))


def resolve(left, right, pivot):
    # A literal (v,b) means v=b. Check exact binary resolution, no weakening.
    a, b = set(left), set(right)
    assert {s for v, s in a if v == pivot} in ({0}, {1})
    sign = next(s for v, s in a if v == pivot)
    assert {s for v, s in b if v == pivot} == {1 - sign}
    return (a | b) - {(pivot, 0), (pivot, 1)}


def recover_pins(bits, rows):
    nz = resolve(rows[0], rows[1], U)
    assert nz == {(Z, 0)}
    for i, b in enumerate(bits):
        j = 2 + 4 * i
        pair = resolve(rows[j + 2], nz, Z)
        assert resolve(pair, rows[j + 1 - b], y(i)) == {(x(i), b)}


def profile(rows):
    assert len({frozenset(c) for c in rows}) == len(rows)
    assert all(len({v for v, _ in c}) == len(c) for c in rows)
    return (tuple(tuple(v for v, _ in c) for c in rows),
            tuple((len(c), sum(b for _, b in c)) for c in rows),
            Counter(l for c in rows for l in c))


def row_code(row):
    # Encoding.lean: list cons, pair node, unary number, Boolean tree.
    return b"1" + b"".join(b"11" + b"10" * v + b"0" +
                           (b"100" if b else b"0") for v, b in row) + b"0"


def hamming(left, right):
    assert len(left) == len(right)
    return sum(a != b for a, b in zip(left, right))


def check_pins():
    tests = pairs = 0
    for d in range(6):
        reference = profile(tuple(pins((0,) * d)))
        cases = {}
        for bits in words(d):
            rows = tuple(pins(bits))
            assert profile(rows) == reference
            recover_pins(bits, rows)
            for a in words(2 * d + 2):
                expected = a[Z] == 0 and all(a[x(i)] == b and a[y(i)] != b
                                             for i, b in enumerate(bits))
                assert holds(rows, a) == expected
                tests += 1
            cases[bits] = (tuple(b for c in rows for _, b in c),
                           b"".join(map(row_code, rows)) + b"0")
        for a, b in combinations(cases, 2):
            h = hamming(a, b)
            assert hamming(cases[a][0], cases[b][0]) == 4 * h
            assert hamming(cases[a][1], cases[b][1]) == 12 * h
            pairs += 1
    print(f"pins d=0..5 assignments={tests} unordered pairs={pairs} "
          "sign distance=4h tape distance=12h")


def check_tree():
    # Formula.lean, pointerClause and leafClause. These small parameters
    # have fewer leaves than strings, but do not satisfy s >= 4 n^3.
    n, ell, d = 3, 2, 3
    s = 2**ell
    addresses, copies = tuple(words(ell)), tuple(words(2))
    names = {}

    def var(*key):
        return names.setdefault(key, 2 * d + 2 + len(names))

    def selectors(i, v, t):
        return tuple((var("sel", i, v, j), 1 - bit) for j, bit in enumerate(t))

    def address(i, v, t, e, q):
        return tuple((var("ptr", i, v, t, e, j), 1 - bit)
                     for j, bit in enumerate(q))

    pointers = []
    for i, v, w, t, r, e, k, b in product(range(n), addresses, addresses, copies,
                                         copies, BITS, range(n), BITS):
        pointers.append(selectors(i, v, t) + selectors(i + 1, w, r)
                        + address(i, v, t, e, w)
                        + ((var("str", i, v, t, k), 1 - b),
                           (var("str", i + 1, w, r, k), e if k == i else b)))
    assert len(pointers) == 64 * n**2 * s**2
    assert all(len(c) == ell + 6 for c in pointers)

    # Three unit pins in the old table and one fixed acceptance clause.
    accept = ((0, 1), (1, 0), (2, 1))
    old = {bits: [] for bits in words(d)}
    guarded = []
    local = 0
    for v, (j, q), t in product(addresses, enumerate(addresses), copies):
        test = selectors(n, v, t) + address(n, v, t, 0, q)

        def leaf(k, b):
            return test + ((var("str", n, v, t, k), 1 - b),)

        for bits, rows in old.items():
            clause = ((j, bits[j]),) if j < d else accept
            rows.extend(leaf(k, b) for k, b in clause)
        if j == d:
            guarded.extend(leaf(k, b) for k, b in accept)
            continue
        pair = tuple(leaf(j, b) + ((x(j), 1 - b),) for b in BITS)
        guarded.extend(pair)
        for b in BITS:
            assert resolve(pair[b], [(x(j), b)], x(j)) == set(leaf(j, b))
        # Direct truth table, including selector and pointer mismatches.
        for sel, adr, value, b in product(copies, addresses, BITS, BITS):
            a = {x(j): b, var("str", n, v, t, j): value}
            a.update({var("sel", n, v, h): c for h, c in enumerate(sel)})
            a.update({var("ptr", n, v, t, 0, h): c for h, c in enumerate(adr)})
            assert holds(pair, a) == (sel != t or adr != q or value != b)
            local += 1

    # The entire common prefix is identical, including its serialized
    # contents. Stream its code once and compare only the remaining bits.
    common = tuple(pointers + guarded)
    prefix_len = sum(len(row_code(c)) for c in common)
    suffix = {}
    base = profile(common + tuple(pins((0,) * d)))
    accepted = 0
    for bits, leaves in old.items():
        controls = tuple(pins(bits))
        rows = common + controls
        assert profile(rows) == base
        table = tuple(((j, b),) for j, b in enumerate(bits)) + (accept,)
        decisions = [a for a in words(n) if holds(table, a)]
        assert decisions == ([bits] if holds([accept], bits) else [])
        accepted += bool(decisions)
        for spare in BITS:
            fixed = {Z: 0, U: spare}
            for i, b in enumerate(bits):
                fixed.update({x(i): b, y(i): 1 - b})
            assert residual(rows, fixed) == tuple(pointers + leaves)
        before = sum(map(len, pointers + leaves))
        after = sum(map(len, rows))
        assert after - before == 4 * d * s * (ell + 5) + 10 * d + 4
        assert 3 + 4 * d + 8 * d * s <= after - before
        suffix[bits] = b"".join(map(row_code, controls)) + b"0"
    assert accepted == 7
    assert len(set(map(len, suffix.values()))) == 1
    for a, b in combinations(suffix, 2):
        assert hamming(suffix[a], suffix[b]) == 12 * hamming(a, b)
    print(f"schema n={n} ell={ell} s={s} copies={len(copies)} "
          f"pointers={len(pointers)} guarded and fixed leaves={len(guarded)}")
    print(f"local guard assignments={local} table SAT={accepted}/8 "
          f"exact restrictions={2 * len(old)} full formula pairs=28")
    print(f"old literals={before} new literals={after} rows={len(rows)} "
          f"tape bits={prefix_len + len(suffix[(0,) * d])}")
    print("PASS ordered incidence, signed row and column counts, distinct rows "
          "and variables per row, resolution steps, projections and tape distances")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization to enable assertions.")
    check_pins()
    check_tree()
