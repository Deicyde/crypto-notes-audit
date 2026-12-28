"""Exact checks of Note 213, Proposition 5.5. Only the Python standard library."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


class Group:
    def __init__(self, orders):
        self.d = sum(q - 1 for q in orders)
        self.elts = list(product(*(range(q) for q in orders)))
        self.n = len(self.elts)
        self.full = (1 << self.n) - 1
        ids = {a: i for i, a in enumerate(self.elts)}
        self.add = [[ids[tuple((x + y) % q for x, y, q in zip(a, b, orders))]
                     for b in self.elts] for a in self.elts]

    def shift(self, s, a):
        row = self.add[a]
        return sum(1 << row[b] for b in bits(s))

    def sums(self, seq):
        s = 1
        for a in seq:
            s |= self.shift(s, a)
        return s

    def subgroups(self):
        found = {1}
        todo = [1]
        while todo:
            h = todo.pop()
            for a in bits(self.full ^ h):
                t = h
                while (u := t | self.shift(t, a)) != t:
                    t = u
                if t not in found:
                    found.add(t)
                    todo.append(t)
        return found


def pairs(orders):
    g = Group(orders)
    # Negating a position multiplies its factor by a unit. Keep one sign.
    letters = [a for a in range(1, g.n) if a <= g.add[a].index(0)]

    @lru_cache(None)
    def poly(seq):
        if not seq:
            return 1
        t = poly(seq[:-1])
        return t ^ g.shift(t, seq[-1])

    dead = [a for a in combinations_with_replacement(letters, g.d - 1)
            if poly(a) == g.full]
    indices = range(2*g.d - 2)
    complements = [tuple(i for i in indices if i not in selected)
                   for selected in combinations(indices, g.d)]
    failures = 0
    stranded = 0
    for a, b in combinations_with_replacement(dead, 2):
        assert g.sums(a) == g.sums(b) == g.full
        for e in set(a + b):
            assert not poly(a + (e,)) and not poly(b + (e,))
        entries = tuple(sorted(a + b))
        has_full = False
        for left, rest in zip(combinations(entries, g.d), complements):
            if poly(left):
                has_full = True
                if poly(tuple(entries[i] for i in rest)):
                    break
        else:
            if has_full:
                stranded += 1
            else:
                failures += 1
    count = len(dead) * (len(dead) + 1) // 2
    assert bool(failures) == (4 in orders)
    print(orders, 'blocked sides', len(dead), 'blocked pairs', count,
          'no full side', failures, 'only zero remainders', stranded)


def family(k):
    g = Group((4,) + (2,) * (k - 1))
    e = 1 << (k - 1)
    h = e * 2
    basis = (e,) + tuple(e + (1 << i) for i in range(k - 1))
    pool = tuple(sorted(basis * 2 + (h,) * 3))

    @lru_cache(None)
    def poly(seq, subgroup=1):
        # Begin with the subgroup sum. Coefficients then give sums on cosets.
        if not seq:
            return subgroup
        t = poly(seq[:-1], subgroup)
        return t ^ g.shift(t, seq[-1])

    assert len(pool) == 2 * g.d - 1 and g.sums(pool) == g.full
    assert poly(basis + (h,)) == g.full
    assert all(poly(t) == 0 for t in combinations(pool, g.d))
    expected = {g.sums((h,) + a) for s in range(k + 1) for a in combinations(basis, s)}
    assert len(expected) == 2**k
    valid = set()
    assignments = 0
    groups = g.subgroups()
    for H in groups:
        inside = tuple(z for z in pool if (H >> z) & 1)
        out = tuple(z for z in pool if not (H >> z) & 1)
        # In this family each quotient has at most one factor of order four.
        index = g.n // H.bit_count()
        d = index.bit_length() - 1 + int((H >> h) & 1 == 0)
        assert len(out) >= 2 * d - 1
        if g.sums(inside) != H:
            continue
        for mask in range(1 << len(out)):
            l = tuple(z for i, z in enumerate(out) if (mask >> i) & 1)
            if poly(l, H):
                r = tuple(z for i, z in enumerate(out) if not (mask >> i) & 1)
                if poly(r, H):
                    assert len(l) == len(r) == d
                    valid.add(H)
                    assignments += 1
    assert valid == expected and assignments == 3**k
    print('k', k, 'group order', g.n, 'proper subgroups', len(groups)-1,
          'split subgroups', len(valid), 'ordered index splits', assignments)


for qs in [(2,), (2, 2), (2, 2, 2), (4,), (4, 2), (4, 4), (8,), (8, 2)]:
    pairs(qs)
for k in range(1, 6):
    family(k)
