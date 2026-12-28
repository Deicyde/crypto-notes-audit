"""Exact Lemma 6.2 check. One independent sign per vertex, radius one."""
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial


def patterns():
    # Sites in order: ends of a lifted edge, then two other neighbors of each.
    yield (0, 0, 0, 1, 0, 1)  # loop
    # For a non-loop, each row uses the two half-edges remaining at its end.
    # Keep the ends ordered, but forget the order within each row and sort
    # exterior owner names by their pair of multiplicities.
    for other in product(range(6), repeat=4):
        a, b = other[:2], other[2:]
        if tuple(sorted(a)) != a or tuple(sorted(b)) != b:
            continue
        if a.count(0) == 1 or b.count(1) == 1 or a.count(1) != b.count(0):
            continue
        counts = [(a.count(j), b.count(j)) for j in range(2, 6)]
        if counts != sorted(counts, reverse=True) or max(map(sum, counts)) > 3:
            continue
        yield (0, 1) + other


def rule_masks(i):
    # A mask contains one bit per assignment of the six independent signs.
    masks = [0] * 8
    for x in range(64):
        t = 4 * ((x >> i) & 1) + ((x >> (1-i)) & 1) + ((x >> (2+2*i)) & 3).bit_count()
        masks[t] |= 1 << x
    return [sum(m for t, m in enumerate(masks) if (f >> t) & 1) for f in range(256)]


@lru_cache(None)
def sections(fiber):
    # Hold every other coordinate fixed. The 2^r positions within each section
    # change from assignments of r signs to equal intervals of one threshold.
    result = []
    for y in range(64):
        if y & fiber:
            continue
        initial = [0]
        for x in range(64):
            if x & ~fiber == y:
                initial.append(initial[-1] | (1 << x))
        result.append((initial[-1], initial))
    return result


@lru_cache(None)
def sort_event(A, fiber):
    return sum(order[(A & section).bit_count()] for section, order in sections(fiber))


@lru_cache(None)
def loss(A, B, fiber):
    return 2 * sum(min((A & ~B & s).bit_count(), (B & ~A & s).bit_count())
                   for s, _ in sections(fiber))


def check(w):
    owners = range(max(w) + 1)
    fibers = [sum(1 << i for i, j in enumerate(w) if j == u) for u in owners]
    assert min(fibers) > 0 and sum(fibers) == 63
    strict = exact = violations = worst = 0
    for A, B in zip(left, right):
        D = (A ^ B).bit_count()
        assert A.bit_count() == B.bit_count()
        outcomes = [set(), set()]

        def visit(a, b, unused):
            nonlocal strict, exact
            if not unused:
                outcomes[0].add(a)
                outcomes[1].add(b)
                if w[0] == w[1]:
                    assert a == b
                if (a ^ b).bit_count() < D:
                    strict += 1
                else:
                    exact += 1
                return
            for u in unused:
                c, d = sort_event(a, fibers[u]), sort_event(b, fibers[u])
                assert c.bit_count() == a.bit_count() and d.bit_count() == b.bit_count()
                assert (a ^ b).bit_count() - (c ^ d).bit_count() == loss(a, b, fibers[u])
                visit(c, d, unused - {u})

        visit(A, B, set(owners))
        excess = max((a ^ b).bit_count() for a, b in product(*outcomes)) - D
        violations += excess > 0
        worst = max(worst, excess)
    assert strict + exact == 256 * factorial(len(owners))
    print(''.join(map(str, w)), exact, strict, violations, worst)
    return exact, strict, violations


def k4():
    # Independently trade the four signs on each individual lifted star.
    # Each step sorts two entries. Use the same four threshold bits for all stars.
    bits = list(product((0, 1), repeat=4))
    def event(i, order):
        table = {x: (x[i] == (sum(x)-x[i] >= 2)) for x in bits}
        for j in order:
            def flip(x):
                return x[:j] + (1-x[j],) + x[j+1:]
            table = {x: (min if x[j] else max)(table[x], table[flip(x)]) for x in bits}
        return {x for x in bits if table[x]}

    assert (left[195] ^ right[195]).bit_count() == 24
    for order in permutations(range(4)):
        common = [event(i, order) for i in range(4)]
        own = [event(i, (i,) + tuple(j for j in order if j != i)) for i in range(4)]
        assert all(len(A) == 8 for A in common + own)
        for i, j in combinations(range(4), 2):
            assert len(common[i] ^ common[j]) == (4 if order[0] in (i, j) else 0)
            assert len(own[i] ^ own[j]) == 8
    print('K4, 24 orders and 6 edges: tree 3/8, common 1/4 or 0, center first 1/2')


left, right = map(rule_masks, (0, 1))
print('owners equal strict unsafe_rules max_excess_in_64ths')
results = [check(w) for w in patterns()]
eq, lt, bad = map(sum, zip(*results))
print('patterns', len(results), 'orders with rule', eq+lt, 'equal', eq, 'strict', lt,
      'unsafe pattern-rule pairs', bad)
k4()


def gaussian_check():
    from fractions import Fraction as Q
    gap = 3 - Q(115, 64)
    z = Q(11, 16)
    assert 24 * Q(1, 8) == 64 * Q(3, 64) == 3
    assert gap**2 > z**2 * (3 + Q(1, 64))
    assert Q(199, 500)**2 * 2 * Q(22, 7) < 1
    gain = Q(199, 500) * (z - z**3/6)
    assert 4*gain - 1 > Q(1, 128)
    assert (25**2 + 65**2) / 2 == 2425
    assert 2 * Q(22, 7) < 8
    print('Gaussian margin', gain, 'overlap', 4*gain - 1, '>', Q(1, 128))
    print('Section 7 edge saving > exp(-2425)/512')


gaussian_check()
