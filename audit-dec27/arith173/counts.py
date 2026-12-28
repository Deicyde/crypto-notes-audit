"""Small exact-integer cross-check of the Lean formulas, no source imports."""
from itertools import product


def pair(x, y):
    return (x + y)**2 + x + 1


def bound(previous, a):
    u = previous + (10 * a**2 + 1 + a)
    for _ in range(10):
        assert 2 * pair(u, u) + 1 == 8 * u**2 + 2 * u + 3
        u = 2 * pair(u, u) + 1
    return u


def six(v, c, a):
    k = 10 * a**2 + 1
    links = (v + 3 * c) * a
    return (k * a, links * 2 * k * (k + 2), links * 2 * k * k * (k - 1),
            links * 2 * k * k * a, c * 3 * a * 2 * k * k, c * k)


def enumerate_blocks():
    # The first positive input, after one lift. Enumerate all typed indices.
    k, q, links, clauses = range(11), range(1), range(18), range(5)
    bits = range(2)
    groups = (product(k, q), product(links, bits, k, range(13)),
              (p for p in product(links, bits, k, k, k) if p[-1] != p[-2]),
              product(links, k, k, q, bits), product(clauses, range(3), q, k, k, bits),
              product(clauses, k))
    return tuple(len(set(group)) for group in groups)


blocks = enumerate_blocks()
assert blocks == six(3, 5, 1) and sum(blocks) == 56760
print("a=1 first typed lift, six clause counts:", *blocks, "total", sum(blocks))
for a in range(1, 33):
    k = 10 * a**2 + 1
    v, c = a**2 + a * (a + 1), a + a**3 + a * (a + 2)
    b = bound(0, a)
    typed, arithmetic = sum(six(v, c, a)), sum(six(b + 1, c, a))
    assert arithmetic - typed == (b + 1 - v) * 2 * a * k * (k**2 + k * a + 2)
    assert arithmetic > typed * (16 * a**2)**1012
    if a == 1:
        assert arithmetic == 2948 * b + 50864
        assert arithmetic - typed == 2948 * (b - 2)
        for label, n in (("ordering bound", b), ("arithmetic triples", arithmetic)):
            digits = str(n)
            print(f"{label}: {n.bit_length()} bits, {len(digits)} digits, {digits[:24]}...{digits[-24:]}")
print("Exact excess and strict lower bound verified for first lift at inputs 1 through 32.")
