"""Exact finite checks of the cut equations in Note 166. Python 3.10+."""
from itertools import product

# A table row is (state, displacement), 'A' or 'R'. Symbols -1 and -2 are markers.
def graph(table, word):
    cells = (-1, *word, -2)
    return [table[a] for a in cells]


def orbit(g, start):
    seen, trips = {}, []
    s = len(g[0])
    i, p = 0, start
    while (i, p) not in seen:
        seen[i, p] = len(trips)
        t = g[i][p]
        if t in ('A', 'R'):
            return t, trips
        q, d = t
        if d:
            j = min(i, i+d)
            trips.append((j, q + (s if d > 0 else 0)))
        i, p = i + d, q
        assert 0 <= i < len(g)
    return 'loop', trips


def eliminate(rows):
    """Bit 0 holds the affine constant. Larger bits are variables."""
    pivots = {}
    for x in rows:
        while x > 1:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
        if x == 1:
            return None
    return len(pivots)


def local_system(g, start):
    """One independent left, center and right vector for every tape cell."""
    s = len(g[0])
    def bit(i, d, p):
        return 1 << (1 + (3*i+d+1)*s+p)
    rows = [1 ^ bit(0, 0, start)]
    for i, cell in enumerate(g):
        for p, t in enumerate(cell):
            if t == 'A':
                rows.append(bit(i, 0, p))
            elif t != 'R':
                q, d = t
                rows.append(bit(i, 0, p) ^ bit(i, d, q))
    cuts = [[bit(j, d, p) ^ bit(j+1, d-1, p) for d in (0, 1) for p in range(s)]
            for j in range(len(g)-1)]
    def solvable(z):
        # Each pair of local cut vectors may differ by either 0 or z.
        expanded = rows.copy()
        for j, cut in enumerate(cuts):
            flag = 1 << (1 + len(g)*3*s+j)
            expanded.extend(row ^ (flag if (z >> k) & 1 else 0)
                            for k, row in enumerate(cut))
        return eliminate(expanded) is not None
    return solvable


def coordinate_checks():
    # Every one-state binary machine with legal markers, including stationary moves.
    outcomes = dict.fromkeys(('A', 'R', 'loop'), 0)
    choices = ('A', 'R', (0, 0), (0, 1), (0, -1))
    for l, a, b, r in product(choices[:-1], choices, choices, choices[:3]+choices[-1:]):
        table = {i: (t,) for i, t in zip((-1, 0, 1, -2), (l, a, b, r))}
        for size in range(4):
            for word in product(range(2), repeat=size):
                g = graph(table, word)
                result, moves = orbit(g, 0)
                outcomes[result] += 1
                solve = local_system(g, 0)
                for z in (0, 1, 2):
                    assert solve(z) == (result != 'A' or any(z == 1 << k for _, k in moves))
    print('400 one-state tables, 15 words each, 3 systems each', outcomes)


# A matrix has two rows, each stored as a bit mask. Ordinary states 0,1,2
# encode the nonempty subsets 1,2,3. States 3,4 are tagged copies of 1,3.
H, U, E = 3, 1, (0, 2)
reset = lambda x: (x, x)
tags = {U: 3, H: 4}
triggers = [a for a in product(range(1, 4), repeat=2) if a[0] != a[1]][:5]
symbols = list(product(range(4), repeat=2))


def image(x, a):
    return (a[0] if x & 1 else 0) | (a[1] if x & 2 else 0)


def table_for(two_way, hidden=False):
    states = [1, 2, 3] + ([U, H] if two_way else [None])
    def step(p, a):
        x = states[p]
        if x is None:
            return (p, 1 if a == -1 else -1) if hidden else 'R'
        if a == -1:
            return H-1, 1
        if a == -2:
            return 'A'
        if two_way:
            if p < 3 and x in tags and a == reset(x):
                return tags[x], 1
            if p >= 3 and a in triggers and triggers.index(a) != x-1:
                return triggers.index(a), -1
        y = image(x, a)
        return (y-1, 1) if y else (p, 0)
    return {a: [step(p, a) for p in range(len(states))] for a in [-1, -2]+symbols}


def test_words():
    # Each row gives a middle word, a cut index counting the initial E, and
    # the directional incidence mask expected at that cut.
    for x in (1, 2, 3):
        yield [reset(x), reset(H)], 2, 1 << (5+x-1)
    for x in tags:
        yield [reset(x), reset(x), reset(H)], 3, 1 << (5+tags[x])
    for p in range(5):
        x = H if p != H-1 else U
        yield [reset(x), reset(x), triggers[p], reset(H)], 3, (
            (1 << (5+tags[x])) ^ (1 << p) ^ (1 << (5+x-1)))


def full_rank():
    table = table_for(True)
    counts = dict.fromkeys(('A', 'loop'), 0)
    for size in range(5):
        for w in product(symbols, repeat=size):
            x = H
            for a in w:
                x = image(x, a)
            outcome = orbit(graph(table, w), H-1)[0]
            assert (outcome == 'A') == bool(x)
            counts[outcome] += 1
    print('five states, all words of length 0 to 4', counts)
    masks, failures = [], set()
    cases = 0
    for middle, j, mask in test_words():
        word = [E, *middle, E]
        x = H
        for a in word:
            x = image(x, a)
        assert x == 2
        g = graph(table, word)
        result, path = orbit(g, H-1)
        assert result == 'A'
        visits = [0]*(len(g)-1)
        for i, k in path:
            visits[i] ^= 1 << k
        assert mask == visits[j]
        masks.append(mask)
        solve = local_system(g, H-1)
        for z in range(1024):
            answer = solve(z)
            assert answer == any((row & z).bit_count() % 2 for row in visits)
            if answer:
                failures.add(z)
            cases += 1
    rank = eliminate(m << 1 for m in masks)
    assert rank == 10 and failures == set(range(1, 1024))
    print('selected masks', masks, 'rank', rank)
    print('local systems', cases, 'nonzero kernel directions ruled out', len(failures))


def hidden_cycle():
    # Ordinary states plus an unused state. Only its transitions change.
    z = (1 << (4+H-1)) | (1 << (4+3))
    for hidden in (False, True):
        g = graph(table_for(False, hidden), [E, E])
        result, path = orbit(g, H-1)
        assert result == 'A' and path == [(0, 6), (1, 5), (2, 5)]
        solve = local_system(g, H-1)
        assert not solve(0) and solve(z) != hidden
        print('hidden cycle', hidden, 'projected system solvable', solve(z))


if __name__ == '__main__':
    coordinate_checks()
    full_rank()
    hidden_cycle()
