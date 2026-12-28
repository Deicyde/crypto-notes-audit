"""Finite controls for the full input, the common window and the density endpoint."""
from itertools import combinations

q = 8
H = [255, 170, 204, 240]
assert all(h.bit_count() % 2 == 0 for h in H)
short = [h ^ H[1] if h == 255 else h for h in H]
assert max(h.bit_count() for h in short) < q
block = [x for x in range(256) if not any((x & h).bit_count() % 2 for h in H)]
assert len(block) == 16 and 255 in block
code = {x + 256*y for x in block for y in block}
assert len(code) == 256 and min(w.bit_count() for w in code if w) == 4


def windows(k):
    """The positive-remainder case has one parity predicate on seven of eight slots."""
    assert k > 16
    tests = [[j]*q for j in range(16, k)]
    for i in [0, 8]:
        for h in short:
            row = [i+j for j in range(q) if h & (1 << j)]
            tests.append(row + [16]*(q-len(row)))
    assert len(tests) <= k and all(len(test) == q for test in tests)
    return tests


def compile_windows(k):
    # Each ordered list describes a parity test. Repeated indices cancel in pairs.
    tests = []
    for row in windows(k):
        mask = 0
        for j in row[:q-1]:
            mask ^= 1 << j
        tests.append(mask)
    return tests


def bitsets(n, r):
    for seq in combinations(range(n), r):
        yield sum(1 << j for j in seq)


def neighbors(k, t):
    # Each row omits a different interval of t cyclic successors (starting at itself).
    all_bits = (1 << k) - 1
    return [all_bits ^ sum(1 << ((i+j) % k) for j in range(t)) for i in range(k)]


def contents(x):
    while x:
        y = x & -x
        yield y.bit_length()-1
        x -= y


def union(mask, g):
    hits = 0
    for i in contents(mask):
        hits |= g[i]
    return hits


def full(T, A, Y):
    y = sum(1 << j for j, row in enumerate(Y) if row)
    return (y in code and all(v in code for v in T) and
            any(a and v != y for a, v in zip(A, T)))


print('base code: 256 words, distance 4, length 16, two local blocks')
checks = 0
for k in range(16, 24):
    if k > 16:
        tests = compile_windows(k)
        # Any coordinate window on an all-one word passes the original local H.
        assert (1 << k)-1 not in code and 255 in block
        # Test all 16-bit cores and all remaining assignments independently.
        # Every nonzero suffix is excluded by a singleton test regardless of core.
        assert {x for x in range(1 << 16)
                if not any((x & h).bit_count() % 2 for h in tests)} == code
        for suffix in range(1, 1 << (k-16)):
            assert any(h < (1 << k) and h >= (1 << 16) and
                       h.bit_count() == 1 and (h & (suffix << 16)) for h in tests)
    t = (k+q-1)//q
    g = neighbors(k, t)
    assert all(k-union(p, g).bit_count() < t for p in bitsets(k, t))
    # Every nonzero difference of valid words occurs, since this code is linear.
    assert {x ^ y for x in code for y in code} == code
    masks = list(bitsets(k, t))
    for diff in code - {0}:
        hit = union(diff, g)
        assert all(hit & p for p in masks)
        checks += len(masks)
    table, selector, word = [255]*k, [0]*k, [0]*k
    for matrix in [table, selector, word]:
        for i in range(k):
            for j in range(k):
                selector[0] = int(matrix is not selector)
                before = full(table, selector, word)
                matrix[i] ^= 1 << j
                assert before != full(table, selector, word)
                matrix[i] ^= 1 << j
    print(f'k={k} cutoff={t} minimal sets={len(masks)}, essential bits={3*k*k}')

print(f'{checks} nonzero difference / minimal trial pairs passed')
# Failure control at k=16. The only missing rectangle is a weight-four
# difference against two successful coordinates. Every larger trial set is hit.
diff = next(w for w in sorted(code) if w.bit_count() == 4)
strict = [65535 ^ (3 if diff >> j & 1 else 0) for j in range(16)]
assert all(16-union(p, strict).bit_count() < 3 for p in bitsets(16, 3))
assert union(diff, strict) & 3 == 0
assert union(diff, neighbors(16, 2)) & 3
print('strict graph misses a valid difference at two successes, closed graph hits it')
print('an all-one word passes the old window predicate but violates each new zero constraint')
