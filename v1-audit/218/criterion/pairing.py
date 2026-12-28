"""Check marked completions of actual Boolean hyperplane covers. Python 3.10+."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import factorial


def normalized(a, p):
    u = pow(next(x for x in a[:-1] if x % p), -1, p)
    return tuple(x * u % p for x in a)


def predicted(others, p, n):
    # Rows are (coefficients, right side). Compute the complementary diagonals.
    blocks = []
    for row in others:
        indices = [i for i in range(n) if row[i]]
        b = row[-1]
        v = [0] * (n + 1)
        i = indices[0]
        v[i] = 1
        if len(indices) == 1 and b in (0, 1):
            v[n] = 1 - b
        elif len(indices) == 2:
            j = indices[1]
            if (row[j], b) == (p - 1, 0):
                v[j], v[n] = 1, 1
            elif (row[j], b) == (1, 1):
                v[j] = -1
            else:
                return set()
        else:
            return set()
        blocks.append(v)
    if any(not any(col) for col in list(zip(*blocks))[:-1]):
        return set()
    return {normalized([sum(w * x for w, x in zip((1,) + tail, col))
                        for col in zip(*blocks)], p)
            for tail in product(range(1, p), repeat=len(blocks) - 1)}


def check(n, p, sparse):
    r = (n + 1) // 2
    vertices = list(product(range(2), repeat=n))
    full = (1 << len(vertices)) - 1
    rows, hits, used = [], [], []
    through = [0] * len(vertices)
    for a in product(range(p), repeat=n):
        if next((x for x in a if x), 0) != 1:
            continue
        masks = [0] * p
        for j, x in enumerate(vertices):
            b = sum(c * z for c, z in zip(a, x)) % p
            masks[b] |= 1 << j
            through[j] |= 1 << (len(rows) + b)
        for b in range(p):
            rows.append(a + (b,))
            hits.append(masks[b])
            used.append(sum(1 << i for i in range(n) if a[i]))
    domain = [i for i, s in enumerate(used) if not sparse or s.bit_count() <= 2]

    @lru_cache(None)
    def affine_graph(mask):
        points = [v for j, v in enumerate(vertices) if mask >> j & 1]
        k = n - r
        for free in combinations(range(n), k):
            tab = {sum(v[i] << j for j, i in enumerate(free)): v for v in points}
            if len(tab) != 1 << k:
                continue
            if all((tab[0][i] + sum(tab[1 << j][i] - tab[0][i]
                                    for j in range(k) if z >> j & 1) - v[i]) % p == 0
                   for z, v in tab.items() for i in range(n)):
                return True
        return False

    hist = Counter()
    small_count = 0
    for selected in combinations(domain, r):
        missed, seen = full, 0
        for i in selected:
            missed &= ~hits[i]
            seen |= used[i]
        small = all(used[i].bit_count() <= 2 for i in selected)
        expect = set()
        if small and seen == (1 << n) - 1:
            expect = predicted([rows[i] for i in selected], p, n)
        if not missed:
            assert not expect
            continue
        candidates = (1 << len(rows)) - 1
        rest = missed
        while rest and candidates:
            bit = rest & -rest
            candidates &= through[bit.bit_length() - 1]
            rest ^= bit
        actual = set()
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            j = bit.bit_length() - 1
            if seen | used[j] != (1 << n) - 1:
                continue
            cover = selected + (j,)
            private = []
            for i in cover:
                own = hits[i]
                for t in cover:
                    if t != i:
                        own &= ~hits[t]
                if not own:
                    break
                private.append(own)
            else:
                assert all(x.bit_count() >= 1 << (n - r) for x in private)
                if small:
                    assert all(x.bit_count() == 1 << (n - r) for x in private)
                    small_count += 1
                if missed.bit_count() == 1 << (n - r):
                    assert affine_graph(missed)
                hist[missed.bit_count()] += 1
                actual.add(rows[j])
        if small:
            assert actual == expect
    assert sum(hist.values()) % (r + 1) == 0 or sparse
    layouts = (2 * r * factorial(n) // factorial(r - 1) if n % 2 else
               factorial(n) // factorial(r))
    assert small_count == layouts * (p - 1) ** (r - 1)
    print(f"F{p} n={n} {'sparse' if sparse else 'all'} marks={sum(hist.values())} "
          f"sparse={small_count} private={dict(sorted(hist.items()))}")


for field in (2, 3, 5):
    for dim in range(1, 6 if field == 5 else 7):
        check(dim, field, dim > (5 if field == 2 else 4))

private = [0, 0, 0]
for x, y, z, w in product(range(2), repeat=4):
    tests = [x == y, z - w + 2 * (x + y - 1) == 0, z + w - 1 + 2 * (x + y - 1) == 0]
    assert any(tests)
    if sum(tests) == 1:
        private[tests.index(True)] += 1
assert private == [8, 4, 4]
print("real n=4 denser cover, private counts", private)
