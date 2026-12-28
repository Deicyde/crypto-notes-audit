"""Finite checks for the equality case. Python 3.10+, stdlib only."""
from itertools import combinations

if not __debug__:
    raise RuntimeError("run with Python assertions enabled")


def monotone(n):
    if n == 0:
        return [0, 1]
    lower = monotone(n-1)
    return [x | (y << (1 << (n-1))) for x in lower for y in lower if not (x & ~y)]


def five_bits():
    # Fix the first gate increasing. The second decreases in its first b
    # coordinates, up to complementing that output and permuting coordinates.
    tables = monotone(5)
    assert len(tables) == 7581
    faces = []
    for i, j in combinations(range(5), 2):
        u, v = 1 << i, 1 << j
        for x in range(32):
            if not x & (u | v):
                faces.append(sum(1 << (x+m) for m in (0, u, v, u+v)))
    assert len(set(faces)) == 80

    def signature(f):
        return sum(1 << i for i, m in enumerate(faces) if f & m in (0, m))

    def truth(pred):
        return sum(int(pred(x)) << x for x in range(32))

    inc = [(t, signature(t)) for t in tables]
    for b in range(3):
        decreasing = [truth(lambda x: t >> (x ^ ((1 << b)-1)) & 1) for t in tables]
        other = [(t, signature(t)) for t in decreasing]
        survivors = {(f, g) for f, a in inc for g, c in other if not a & c}
        if b == 0:
            a, c = (truth(lambda x: x.bit_count() >= t) for t in (2, 4))
            expected = {(a, c), (c, a)}
        elif b == 1:
            def row(t0, t1):
                return truth(lambda x: (x >> 1).bit_count() >= (t1 if x & 1 else t0))
            expected = {(row(4, 1), row(2, 3)), (row(3, 2), row(1, 4))}
        else:
            expected = set()
        assert survivors == expected
        print("5 bits, b", b, "ordered pairs", len(tables)**2,
              "no common 2-face", len(survivors))


def selectors(a):
    truth = range(1 << (1 << a))
    full = len(truth)-1
    want = {0, full}
    for i in range(a):
        bit = sum(((x >> i) & 1) << x for x in range(1 << a))
        want.update((bit, full ^ bit))
    squares = [(x, x | (1 << i), x | (1 << j), x | (1 << i) | (1 << j))
               for i, j in combinations(range(a), 2) for x in range(1 << a)
               if (x >> i) & 1 == 0 and (x >> j) & 1 == 0]
    ok = {f for f in truth if all(((f >> x) & 1)+((f >> w) & 1)
                                   == ((f >> y) & 1)+((f >> z) & 1)
                                   for x, y, z, w in squares)}
    assert ok == want
    print("prefix bits", a, "truth tables", len(truth), "passing every square", len(ok))
    return ok


def circuit(a, r, selectors):
    k = 1 << r
    n = 3*k*(1 << a)-1
    cases = 0
    # Check every possible total count w and feasible exceptional bit e.
    for w in range(n+1):
        u = 0
        for i in reversed(range(a)):
            u += int(w-3*k*u >= 3*k*(1 << i)) << i
        assert u == w//(3*k)
        choices = [(f >> u) & 1 for f in selectors]
        choices += [e for e in (0, 1) if 0 <= w-e < n]
        for swap in choices:
            g = int(w+k*swap >= 3*k*u+2*k)
            h = int(w-k*swap >= 3*k*u+k)
            assert g+h == (w % (3*k))//k
            v = 0
            for j in reversed(range(r)):
                last = int(w-3*k*u-k*(g+h)-v >= (1 << j))
                v += last << j
            assert v == w % k and last == w % 2
            cases += 1
    return cases


five_bits()
total = 0
for prefix in range(5):
    choices = selectors(prefix)
    for tail in range(1, 6):
        total += circuit(prefix, tail, choices)
print("prefix lengths 0..4, tail lengths 1..5, count and order cases", total)
