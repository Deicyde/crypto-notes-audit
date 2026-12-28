"""Finite checks for the two-width label hybrid. Run python3 -I -B test.py.

Only the tiny laws below are used for the hybrid. The two predictors read
oracle bits, never the target labels. No asymptotic hardness is tested.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

BITS = (0, 1)
PAIRS = tuple(product(BITS, repeat=2))


def promise(raw, n):
    # forr = raw / (n sqrt(n)). Keep the sign check when squaring YES.
    if raw >= 0 and 25 * raw**2 >= 9 * n**3:
        return 1
    if 10_000 * raw**2 <= n**3:
        return 0
    return None


def read(table):
    # Addresses (false, 00...0), (false, 10...0), in that order.
    return table[0] ^ table[len(table) // 4]


def make_law(k, tilt):
    # Definitions.lean: z(false,i) precedes z(true,j), bit 1 means -1.
    # Binary indices have their first coordinate at the most significant bit.
    n = 1 << k
    half = tuple(product(BITS, repeat=n))
    rows = tuple(tuple(1 - 2 * ((i & j).bit_count() % 2) for j in range(n))
                 for i in range(n))
    counts, representatives = Counter(), {}
    for y in half:
        hy = [sum(h * (1 - 2 * bit) for h, bit in zip(row, y)) for row in rows]
        for x in half:
            raw = sum((1 - 2 * bit) * val for bit, val in zip(x, hy))
            b = promise(raw, n)
            counts[b] += 1
            if b is not None and x[0] == 0 and read(x + y) == b:
                representatives.setdefault(b, x + y)
    assert counts.total() == 2 ** (2 * n) and set(representatives) == set(BITS)

    # One representative per label, plus its simultaneous sign reversal.
    # Within either label, the first bit is an independent biased coin.
    law = {}
    for b, c in PAIRS:
        table = tuple(z ^ c for z in representatives[b])
        # Cross-check all chosen tables directly from the coordinate formula.
        raw = sum((-1) ** (table[i] + table[n + j] +
                           sum(((i >> a) & 1) * ((j >> a) & 1) for a in range(k)))
                  for i in range(n) for j in range(n))
        assert promise(raw, n) == b == read(table) and table[0] == c
        law[table] = (b, (tilt if c else 1 - tilt) / 2)
    assert len(law) == 4
    for b in BITS:
        assert sum(p for actual, p in law.values() if actual == b) == Q(1, 2)
    print(f"k={k} total={counts.total()} YES={counts[1]} NO={counts[0]} "
          f"outside={counts[None]} selected=4 first-bit probability={tilt}")
    return law


def parity(tables):
    # For either fixed advice value, each answer uses only the other width.
    a, b = map(read, tables)
    return ((b, a), (1 - b, 1 - a))


def mixed(tables):
    # These two answer vectors sometimes coincide.
    a, b = map(read, tables)
    u, v = (z[0] for z in tables)
    return ((a ^ v, b ^ u), (b ^ u, a ^ v))


def joint(laws):
    for z in product(*laws):
        (a, p), (b, q) = (law[t] for law, t in zip(laws, z))
        yield z, (a, b), p * q


def hybrid(laws, predict, replaced):
    # Replace just the selected targets. Both oracle tables remain visible.
    prob = Q(0)
    for z, true, p in joint(laws):
        answers = predict(z)
        for fake in PAIRS:
            target = tuple(fake[i] if i in replaced else true[i] for i in BITS)
            prob += p * (target in answers) / 4
    return prob


def step(laws, predict, i, second):
    # Freeze the other table and (if already replaced) its independent label.
    # A[forced,actual] conditions the current table on the actual promise.
    total = bound = Q(0)
    signs = Counter()
    for other, (label, p) in laws[1 - i].items():
        frozen = BITS if second else (label,)
        for target in frozen:
            A = Counter()
            before = after = Q(0)
            for current, (actual, q) in laws[i].items():
                z = (other, current) if i else (current, other)
                answers = predict(z)
                old = (target, actual) if i else (actual, target)
                before += q * (old in answers)
                for forced in BITS:
                    test = (target, forced) if i else (forced, target)
                    hit = test in answers
                    after += q * hit / 2
                    A[forced, actual] += 2 * q * hit
            d0, d1 = (A[b, 1] - A[b, 0] for b in BITS)
            cost = (d1 - d0) / 4
            assert before - after == cost
            signs[(cost > 0) - (cost < 0)] += 1
            total += p * cost / len(frozen)
            bound += p * (abs(d0) + abs(d1)) / (4 * len(frozen))
    return total, bound, signs


def check(laws, predict, expected):
    size = 2
    synthetic = Q(0)
    for z, true, p in joint(laws):
        answers = predict(z)
        assert len(answers) == size and set(answers) <= set(PAIRS)
        synthetic += p * len(set(answers)) / 4
        if predict is parity:
            assert answers[true[0] ^ true[1]] == true
    assert synthetic == hybrid(laws, predict, BITS) <= Q(size, 4)
    signs = Counter()
    for i in BITS:
        probs = [hybrid(laws, predict, S) for S in ((), (i,), BITS)]
        assert tuple(probs) == expected[i]
        budget = Q(0)
        for j in BITS:
            change, bound, slices = step(laws, predict, i ^ j, j == 1)
            assert probs[j] - probs[j + 1] == change and abs(change) <= bound
            budget += bound
            signs.update(slices)
        assert probs[0] <= synthetic + budget
        print(f"{predict.__name__} order={2+i},{3-i} success="
              + " -> ".join(map(str, probs)) + f" absolute gap budget={budget}")
    assert signs.total() == 24
    print(f"{predict.__name__} frozen costs +/0/-={signs[1]}/{signs[0]}/{signs[-1]} "
          f"synthetic={synthetic} list bound={Q(size, 4)}")
    return signs


def main():
    laws = (make_law(2, Q(1, 3)), make_law(3, Q(2, 5)))
    half = Q(1, 2)
    # Each fixed advice/coordinate acceptance event has zero YES minus NO gap.
    for advice, i in PAIRS:
        gap = sum(2 * p * (2 * true[i] - 1) * parity(z)[advice][i]
                  for z, true, p in joint(laws))
        assert gap == 0
    print("parity fixed-advice coordinate gaps=0,0,0,0")
    check(laws, parity, [(1, half, half)] * 2)
    signs = check(laws, mixed, [(Q(7, 15), middle, Q(3, 8))
                                for middle in (Q(5, 12), Q(2, 5))])
    assert signs[1] and signs[-1]
    print("PASS exact rational checks on 16 table pairs and 48 frozen slices")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization to enable assertions.")
    main()
