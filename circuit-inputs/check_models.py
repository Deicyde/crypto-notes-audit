"""Independent finite checks of the thresholds and quantifier conventions in Note 146."""
from fractions import Fraction
from itertools import product


def ip(x, y):
    return (x & y).bit_count() % 2


def truth_mask(rows, fn):
    return sum(1 << (rows*x + y) for x, y in product(range(rows), repeat=2) if fn(x, y))


def rectangles(rows):
    return {truth_mask(rows, lambda x, y: a >> x & b >> y & 1)
            for a, b in product(range(1 << rows), repeat=2)}


def quantifier_tests():
    # Boolean functions on one bit per player, expressed as 4-bit truth tables.
    rb = rectangles(2)
    co = {15 ^ r for r in rb}
    either = truth_mask(2, lambda x, y: x or y)
    both = truth_mask(2, lambda x, y: x and y)
    assert either in co - rb and both in rb - co
    alternating = co
    for k in range(8):
        assert alternating == (co if k % 2 == 0 else rb)
        alternating = {15 ^ f for f in alternating}
    # One quantified bit allows union of two rectangles.
    assert {r | t for r, t in product(rb, repeat=2)} == set(range(16))
    print('One bit per party, zero-width levels 0..7 alternate between 10 co-rectangles and 10 rectangles.')
    print('x OR y fails at level 1 with zero witness bits, and all 16 tables pass with one witness bit.')


def parity_tree(leaves):
    # Count each leaf as one cross-party AND, then use three gates per XOR.
    if len(leaves) == 1:
        return leaves[0], 1, 1
    split = len(leaves)//2
    a, ga, da = parity_tree(leaves[:split])
    b, gb, db = parity_tree(leaves[split:])
    return (a or b) and ((not a) or (not b)), ga+gb+3, max(da, db)+2


def depth_tests():
    for n in range(4):
        rows = 1 << n
        rb = rectangles(rows)
        co = {(1 << (rows*rows)) - 1 ^ r for r in rb}
        target = truth_mask(rows, ip)
        assert (target in (rb | co)) == (n <= 1)
        print(f'n={n}: exact at depth one = {target in (rb | co)}, distinct rectangle/complement tables = {len(rb | co)}')
    for n in range(1, 8):
        rows = range(1 << n)
        success = sum(max(sum(ip(x, y) == c for y in rows) for c in (0, 1)) for x in rows)
        score = Fraction(success, len(rows)**2)
        assert score == Fraction(1, 2) + Fraction(1, 2**(n+1))
        assert (score >= Fraction(51, 100)) == (n <= 5)
        assert sum(not ip(x, y) for x, y in product(rows, repeat=2)) == success
        assert sum(ip(x, y) == (x & 1) for x, y in product(rows, repeat=2)) == success
        # Depth-two construction, one AND per nonzero row and a final OR.
        for x, y in product(rows, repeat=2):
            outputs = [int(x == u and ip(u, y)) for u in range(1, len(rows))]
            assert len(outputs) + 1 == 2**n and any(outputs) == bool(ip(x, y))
            bits = [(x >> j & 1) * (y >> j & 1) for j in range(n)]
            value, gates, depth = parity_tree(bits)
            assert value == sum(bits) % 2 == ip(x, y)
            assert gates == 4*n-3 and depth == 1 + 2*(n-1).bit_length()
        print(f'n={n}: best one-party score = {score}, exact depth-two witness = {2**n} gates, tree (gates,depth) = {(gates, depth)}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    quantifier_tests()
    depth_tests()
