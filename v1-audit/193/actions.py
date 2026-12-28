"""Finite checks for Actions.md. Python 3.10+, no third-party dependencies."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product

def arrow_colours(s):
    """Alternately colour the arrows incident at input and output pairs."""
    n = len(s)
    inv = [0] * n
    for i, j in enumerate(s):
        inv[j] = i
    colour = {}
    for start in range(n):
        if start in colour:
            continue
        todo = [(start, 0)]
        while todo:
            i, c = todo.pop()
            if i in colour:
                assert colour[i] == c
                continue
            colour[i] = c
            todo.extend([(i ^ 1, 1-c), (inv[s[i] ^ 1], 1-c)])
    return tuple(tuple(s[i] if colour[i] == c else s[i ^ 1] ^ 1
                       for i in range(n)) for c in (0, 1))

def paired(p):
    return all(p[i ^ 1] == (x ^ 1) for i, x in enumerate(p))

def distance(p, q):
    return sum(x != y for x, y in zip(p, q))

def projection():
    for n in (2, 4, 6, 8):
        points = tuple(range(n))
        targets = [p for p in permutations(points) if paired(p)]
        # Each arrow and its partner must be present across the two colours.
        # This implies the agreement identity for every target at once.
        checked = 0
        for s in permutations(points):
            p, q = arrow_colours(s)
            assert paired(p) and paired(q)
            assert tuple(sorted(p)) == tuple(sorted(q)) == points
            for i in points:
                assert sorted((p[i], q[i])) == sorted((s[i], s[i ^ 1] ^ 1))
            if n <= 6:
                for t in targets:
                    assert distance(p, t) + distance(q, t) == 2 * distance(s, t)
                    checked += 1
        print(f'n={n}: all arrow identities, {len(targets)} paired targets, '
              f'{checked} explicit distance identities')
    t = ((0, 1, 2, 3), (2, 3, 0, 1))
    s = (0, 3, 2, 1)
    assert [distance(s, x) for x in t] == [2, 2]
    assert min(max(distance(p, x) for x in t) for p in permutations(range(4))
               if paired(p)) == 4
    print('Two targets on 4 points: best worst error grows from 2 to 4')

def compose(p, q):
    """Product in traversal order."""
    return tuple(q[x] for x in p)

def trim(s, n):
    """Keep arrows inside P, then complete arbitrarily."""
    holes = iter(sorted(set(range(n)) - set(s[:n])))
    return tuple(y if y < n else next(holes) for y in s[:n])

def outer(s, n):
    """Keep intact pairs and match all remaining pairs arbitrarily."""
    good = {i: y for i, y in enumerate(s[:n]) if y < n and s[i ^ 1] == (y ^ 1)}
    holes = iter(sorted(set(range(n)) - set(good.values())))
    return tuple(good[i] if i in good else next(holes) for i in range(n))

def incidence():
    # Two 2-cycles, a fixed point and a 3-cycle. All possible third maps are
    # tested against four triangles sharing that edge. The first two arrows
    # are evaluated separately on the full set and the paired subset.
    tau = (1, 0, 3, 2, 4, 6, 7, 5)
    points = tuple(range(8))
    P = 4
    def comm(s):
        return distance(compose(tau, s), compose(s, tau))
    def sample(k):
        # A reproducible permutation of 8 letters from its factoradic digits.
        pool = list(points)
        ans = []
        while pool:
            k, j = divmod(k, len(pool))
            ans.append(pool.pop(j))
        return tuple(ans)
    budget_wins = ties = 0
    for k, s in enumerate(permutations(points)):
        colours = arrow_colours(trim(s, P))
        totals = [0, 0]
        partial = raw = bound = 0
        for j in range(4):
            a = sample(71*k + 491*j)
            b = sample(137*k + 2029*j)
            aa, bb = outer(a, P), outer(b, P)
            assert paired(aa) and paired(bb)
            assert distance(a[:P], aa) <= comm(a)
            assert distance(b[:P], bb) <= comm(b)
            target = tau if j == 3 else points
            prefix = compose(aa, bb)
            err = distance(compose(compose(a, b), s), target)
            raw += err
            bound += err + comm(a) + comm(b)
            partial += distance(compose(prefix, s), target[:P])
            for i, c in enumerate(colours):
                totals[i] += distance(compose(prefix, c), target[:P])
        assert min(totals) * 2 <= sum(totals) <= 2 * partial <= 2 * bound
        budget_wins += min(totals) < max(totals)
        ties += min(totals) == max(totals)
    print(f'8 points with 1-, 2- and 3-cycles: {budget_wins} strict choices, {ties} ties')

def constants():
    # The third coordinate on a type-3 coset is a translate of all of K.
    # The other two membership bits are constant on the coset.
    q = 1 << 16
    incidence_counts = Counter()
    for a, b in product(range(2), repeat=2):
        for shift in (0, 1, 0xace1, q - 1):
            lit = sum(a * b * ((x ^ shift) < q//2) for x in range(q))
            assert lit in (0, q//2) and q - lit >= q//2
            incidence_counts[lit] += 1
    assert sum(k*v for k,v in incidence_counts.items()) * 8 == q * 16
    print('Sampled field translations, lit counts per type-3 coset:', dict(incidence_counts))
    r = F(119, 1024)
    mean = F(7,8) + 2*F(1,8)
    cost = mean + 2*2
    for factor, label in ((2, 'Theorem 6.1'), (1, 'Union.md')):
        relators = 1 - F(1,200) * (1 + factor * 3 / r)
        table = 1 - F(1,600) * (2 + factor * cost / r)
        threshold = 1 / (3 + factor * cost / r)
        assert table > F(1,600) and relators > F(1,200)
        print(f'{label}: fixed at 1/200 = {relators}, fixed at 1/600 = {table}, '
              f'table contradiction for epsilon < {threshold}')

if __name__ == '__main__':
    projection()
    incidence()
    constants()
