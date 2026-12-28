"""Check the missed-face argument of Note 218 with labelled integer equations."""
from itertools import product, combinations
from functools import lru_cache


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask -= b


def support(row):
    return sum(1 << i for i, a in enumerate(row[0]) if a)


def value(a, v):
    return sum(x for i, x in enumerate(a) if v >> i & 1)


def traces(rows):
    n = len(rows[0][0])
    return [sum(1 << j for j, (a, b) in enumerate(rows) if value(a, v) == b)
            for v in range(1 << n)]


@lru_cache(None)
def minimal_covers(hits, r):
    # A label set covers a face iff it meets the set of hits at each point.
    return tuple(j for j in range(1, 1 << r)
                 if all(j & h for h in hits)
                 and all(any(j & h == b for h in hits) for b in bits(j)))


def check(rows, hits, every=True, start=1):
    n = len(rows[0][0])
    m = len(rows)
    whole = (1 << m) - 1
    assert 0 not in hits and set(bits(whole)) <= set(hits)
    use = [support(row) for row in rows]
    assert min(use)

    def variables(j):
        v = 0
        for b in bits(j):
            v |= use[b.bit_length()-1]
        return v

    assert variables(whole) == (1 << n) - 1
    count = losses = 0
    for d in (range(whole) if every else [start]):
        f = variables(d)
        remain = whole ^ d
        r = remain.bit_count()
        t = n - f.bit_count()
        faces = {}
        for x, h in enumerate(hits):
            if not h & d:
                faces.setdefault(x & f, set()).add(h)
        assert faces
        choices = set()
        for family in faces.values():
            count += 1
            blocks = minimal_covers(frozenset(family), m)
            assert blocks and all(not j & d for j in blocks)
            if blocks != (remain,):
                losses += 1
                assert t <= 2*r - 4
            choices.update(blocks)

        @lru_cache(None)
        def longest(u):
            if u == remain:
                return 0
            steps = []
            for j in choices:
                add = j & ~u
                if add:
                    new = (variables(j) & ~variables(u | d)).bit_count()
                    assert new <= 2 * add.bit_count() - 2
                    steps.append(1 + longest(u | j))
            assert steps  # Every missing label has a private point on some face.
            return max(steps)

        length = longest(0)
        assert t <= 2*r - 2*length
        if d and f.bit_count() <= 2*d.bit_count() - 2:
            assert 2*m - n >= 2 + 2*length
            if len(choices) > 1:
                assert 2*m - n >= 6
        if not every:
            return length, choices
    return count, losses


def scan(n, m):
    full = (1 << (1 << n)) - 1
    forms = {}
    for a in product((-1, 0, 1), repeat=n):
        if next((x for x in a if x), 0) != 1:
            continue
        target = {}
        for v in range(1 << n):
            b = value(a, v)
            target[b] = target.get(b, 0) | 1 << v
        for b, mask in target.items():
            forms[a, b] = mask
    tested = valid = faces = losses = 0
    for rows in combinations(forms, m):
        tested += 1
        masks = [forms[e] for e in rows]
        union = used = 0
        for e, mask in zip(rows, masks):
            union |= mask
            used |= support(e)
        if union != full or used != (1 << n)-1:
            continue
        hits = [sum(1 << j for j, mask in enumerate(masks) if mask >> v & 1)
                for v in range(1 << n)]
        if not set(bits((1 << m)-1)) <= set(hits):
            continue
        valid += 1
        a, b = check(rows, hits)
        faces += a
        losses += b
    print('n', n, 'm', m, 'tested', tested, 'essential', valid,
          'missed faces', faces, 'with a dispensable label', losses)


def example(sizes, shared=False, crowded=False):
    k = len(sizes)
    p = 2*k
    n = p + 2*(sizes[0] if shared else sum(sizes))
    def unit(i):
        return tuple(int(j == i) for j in range(n))
    def pair(i):
        return tuple(x-y for x, y in zip(unit(i), unit(i+1)))
    rows = [(tuple(int(i < p) for i in range(n)), k)]
    start = p
    for j, size in enumerate(sizes):
        if not shared or not j:
            rows += [(pair(i), 0) for i in range(start, start+2*size, 2)]
        a = tuple(x+int(start <= i < start+2*size)
                  for i, x in enumerate(pair(2*j)))
        rows.append((a, size))
        if not shared:
            start += 2*size
    assert 2*len(rows) == n+2
    mask = 1
    if crowded:
        # The extra z_i=1 equations make the chosen prefix crowded.
        rows = [(a + (2*int(i > 0 and sum(a) != 0),)*p, b)
                for i, (a, b) in enumerate(rows)]
        mask |= ((1 << p)-1) << len(rows)
        n += p
        rows += [(unit(i), 1) for i in range(n-p, n)]
        assert 2*mask.bit_count()-2 == 2*p
    length, choices = check(rows, traces(rows), every=False, start=mask)
    if shared:
        assert rows[-1][0][p:] == rows[-2][0][p:] and any(rows[-1][0][p:])
        assert rows[-1][1] == rows[-2][1]
        assert len(choices) == 2
    else:
        assert len(choices) == k
        assert not any(j & h for j, h in combinations(choices, 2))
    assert length == k
    if crowded:
        assert 2*len(rows) - n == 2 + 2*length
    print('crowded' if crowded else 'shared' if shared else 'disjoint', sizes, 'n', n, 'm', len(rows),
          'choices', len(choices), 'longest', length)


for dim, size in [(2, 2), (3, 3), (3, 4), (4, 3)]:
    scan(dim, size)
for sizes in [(1, 1), (1, 2), (1, 3), (1, 1, 1), (1, 1, 1, 1)]:
    example(sizes)
for size in range(1, 6):
    example((size, size), shared=True)
example((1, 1), crowded=True)
