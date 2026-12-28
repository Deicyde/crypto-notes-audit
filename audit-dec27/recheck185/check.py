"""Finite checks for the two slot operations and the block-word argument."""
from collections import Counter
from itertools import product

F = range(4)


def mul(x, y):
    """GF(4) in the basis 1,a with a²=a+1."""
    z = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
    return z ^ 7 if z & 4 else z


def tr(x):
    t = x ^ mul(x, x)
    assert t in (0, 1)
    return t


def part(seq):
    if not seq:
        yield ()
        return
    first, *tail = seq
    for r in part(tail):
        yield ((first,),) + r
        for j in range(len(r)):
            yield r[:j] + ((first,) + r[j],) + r[j+1:]


def rhs(terms, partition):
    active = 0
    for block in partition:
        bit_table = 0
        for i in block:
            bit_table ^= terms[i]
        active += bit_table != 0
    return (11 - active) % 2


def slots():
    symbols = list(product(F, repeat=4))
    partitions = list(part(list(range(5))))
    assert len(partitions) == 52
    cases = 0
    for T, O, c in product(F, repeat=3):
        def table(f):
            return sum(tr(mul(c, f(u, v, w, z))) << j
                       for j, (u, v, w, z) in enumerate(symbols))

        zbit = table(lambda u, v, w, z: z)
        terms = (table(lambda u, v, w, z: mul(T, mul(u, v))),
                 table(lambda u, v, w, z: mul(T ^ O, w)),
                 table(lambda u, v, w, z: O), zbit, zbit)
        original = rhs(terms, ((0, 1, 2), (3,), (4,)))
        assert original == (c == 0 or T == O == 0)
        # When the shifted point coincides, all 52 partitions are possible.
        # Keeping its singleton covers the case of a distinct shifted point.
        for grouping in partitions:
            assert rhs(terms, grouping) >= original
            cases += 1
    print(f"GF(4) vanishing: {cases} coefficient/scalar/partition cases")

    cases = 0
    values = list(product(F, repeat=2))
    for p, r, c in product(values, values, F):
        slot = lambda x, z: p[x] ^ r[x] ^ z
        for x, z, y in product(range(2), F, F):
            assert r[x] ^ y ^ slot(x, z) == p[x] ^ y ^ z
        vanish = all(tr(mul(c, slot(x, z))) == 0 for x in range(2) for z in F)
        assert vanish == all(tr(mul(c, z)) == 0 for z in F)
        cases += 1
    print(f"GF(4) redistribution: {cases} pairs of two-entry functions and scalars")


def masks():
    # Two binary cube directions and two independent pairs of masks.
    for target in F:
        hist = []
        for shift in F:
            h = Counter()
            for base, a, b, c, d in product(F, repeat=5):
                arr = (base ^ a, base ^ b, base ^ a ^ b,
                       base ^ shift ^ c, base ^ shift ^ d, base ^ shift ^ c ^ d)
                h[tuple(x == target for x in arr)] += 1
            hist.append(h)
        assert hist[1] == hist[2] == hist[3] != hist[0]
    print("Two-direction cube: all 16384 full hit patterns, zero shift distinguished")


def pads():
    # Three binary blocks and a binary certificate coordinate.
    addresses = list(product(range(2), repeat=4))
    count = 0
    for i, a in product(range(3), addresses):
        def flip(z):
            v = [x ^ y for x, y in zip(a, z)]
            v[0], v[i] = v[i], v[0]
            return tuple(x ^ y for x, y in zip(a, v))
        assert flip(a) == a
        for x, y in product(addresses, repeat=2):
            if x[i] == y[0]:
                assert flip(y)[i] == flip(x)[0]
                assert flip(flip(x)) == x and flip(flip(y)) == y
                count += 1
    print(f"Consistency padding: {count} target/ordered-pair/coordinate cases")


def menus():
    # Three orthogonal signed words on the eight binary linear functions.
    rows = [[(-1)**((j >> i) & 1) for j in range(8)] for i in range(3)]
    corrs = [tuple(abs(sum(a*b for a, b in zip(w, row))) for row in rows)
             for w in product((-1, 1), repeat=8)]
    best = 0
    for u, v in product(corrs, repeat=2):
        score = sum(max(a, b) for a, b in zip(u, v))
        assert score**2 <= 2 * 3 * 8**2
        best = max(best, score)
    assert best < 24
    print(f"All 65536 ordered two-word choices: best absolute oriented sum {best}/24")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    slots()
    masks()
    pads()
    menus()
