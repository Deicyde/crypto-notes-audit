"""Check all wire and type masks on small circuits and replay the polynomial identities."""
from collections import Counter
from itertools import product
from math import factorial


def selectors(values, parity):
    # This implementation tests (b) and (c) by intersecting the selected truth tables.
    out = Counter()
    for m in range(1, 1 << len(values)):
        if m.bit_count() % 2 != 1 or (not parity and m.bit_count() != 1):
            continue
        used = {v for i, v in enumerate(values) if m >> i & 1}
        if len(used) == 1:
            out[used.pop()] += 1
    return out


def circuits(n, s, parity):
    mask = (1 << (1 << n)) - 1
    start = (0, mask) + tuple(sum((i >> j & 1) << i for i in range(1 << n))
                              for j in range(n))
    hist = Counter({start: 1})
    for _ in range(s):
        nxt = Counter()
        for before, count in hist.items():
            reads = selectors(before, parity)
            for a, b in product(reads, repeat=2):
                typ = selectors((a & b, a | b, mask ^ a), parity)
                for y, mult in typ.items():
                    nxt[before + (y,)] += count * reads[a] * reads[b] * mult
        hist = nxt
    totals = Counter()
    for seq, count in hist.items():
        totals[seq[-1]] += count
    return totals


def identities():
    count = 0
    for width in range(1, 15):
        for bits in product((0, 1), repeat=width):
            prefix, pairs = 1, 0
            for j, z in enumerate(bits):
                pairs += prefix * z * sum(bits[j+1:])
                prefix *= 1-z
            assert sum(bits) - 1 == pairs - prefix
            count += 1
    print(f"wide identity: {count} assignments")
    for p in (2, 3, 5, 7):
        for d in (1, 3, 4, 1000, 10**40):
            for t, a, b, y in product((0, 1), repeat=4):
                ok = t * (pow(y, d, p) - a - b + a*b) % p == 0
                assert ok == (not t or y == (a | b))
    print("OR equation: 320 tests")


if __name__ == "__main__":
    assert __debug__
    for n, s in ((1, 4), (2, 3), (4, 3)):
        unique = circuits(n, s, False)
        parity = circuits(n, s, True)
        assert unique.keys() == parity.keys()
        assert all(unique[f] <= parity[f] for f in unique)
        assert unique.total() == 3**s * (factorial(n+1+s) // factorial(n+1))**2
        print(f"n={n}, s={s}, attainable={len(parity)}/{1 << (1 << n)}, "
              f"descriptions={unique.total()} vs {parity.total()}, "
              f"zero table={unique[0]} vs {parity[0]}")
    identities()
